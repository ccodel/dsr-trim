/**
 * @file lsr_data.c
 * @brief Data structures used by `lsr-check`.
 * 
 * @author Cayden Codel (ccodel@andrew.cmu.edu)
 * @date 2025-04-16
 */

#include "lsr_data.h"
#include "../xmalloc.h"
#include "../global_data.h"
#include "../global_parsing.h"
#include "../sr_parser.h"
#include "../logger.h"

srid_t max_line_id = 0;
srid_t current_line = 0;

range_array_t hints;
uint num_RAT_hints = 0;
uint *line_num_RAT_hints = NULL;
uint line_num_RAT_hints_alloc_size = 0;

srid_t *line_ids = NULL;
uint line_ids_alloc_size = 0;

range_array_t deletions;

FILE *lsr_file = NULL;
sr_timer_t timer;

lit_occ_t lit_occ;

cli_opts_t cli;

static srid_t num_parsed_lines = 0;

////////////////////////////////////////////////////////////////////////////////

srid_t get_line_id_for_clause(srid_t clause_id) {
  return line_ids[LINE_NUM_FROM_CLAUSE_ID(clause_id)];
}

srid_t get_line_id_for_line_num(srid_t line_num) {
  return line_ids[line_num];
}

static void store_line_num(srid_t line_num) {
  RESIZE_ARR(line_ids, line_ids_alloc_size, current_line, sizeof(srid_t));
  line_ids[current_line] = line_num;
}

/**
 * @brief Returns the number of RAT hint groups for the current line.
 * 
 * When the parsing strategy is `PS_EAGER`, we store this data in a
 * `line_num`-indexed array. Otherwise, we use `num_RAT_hints`.
 */
uint get_num_RAT_hints(void) {
  if (p_strategy == PS_EAGER) {
    return line_num_RAT_hints[current_line];
  } else {
    return num_RAT_hints;
  }
}

/**
 * @brief Prepares the data structure that stores UP hints to receive hints
 *        for the next addition line.
 * 
 * The caller must set `current_line` to the line being parsed before
 * calling this function.
 */
static void prepare_hints_for_next_addition_line(void) {
  if (p_strategy == PS_EAGER) {
    ra_commit_empty_ranges_until(&hints, current_line);
    RECALLOC_ARR(line_num_RAT_hints, line_num_RAT_hints_alloc_size, 
      current_line, sizeof(uint));
  } else {
    ra_reset(&hints);
    num_RAT_hints = 0;
  }
}

static inline void increment_num_RAT_hint_groups(void) {
  if (p_strategy == PS_EAGER) {
    line_num_RAT_hints[current_line]++;
  } else {
    num_RAT_hints++;
  }
}

/**
 * @brief Marks the given candidate clause as being successfully redundant.
 *        Also increments the `current_line`.
 * 
 * When the parsing strategy is `PS_EAGER`, the clauses are in the formula
 * already, but we need to update the first/last information for the literals
 * and the occurrences for the literals in the clause.
 */
void mark_clause_as_checked(srid_t clause_id) {
  lit_occ_add_clause(&lit_occ, clause_id);
  current_line++;
}

static inline void delete_stored_clauses(void) {
  srid_t *del_iter = get_deletions_start();
  srid_t *del_end = get_deletions_end();
  for (; del_iter < del_end; del_iter++) {
    srid_t clause_id = *del_iter;
    lit_occ_delete_clause(&lit_occ, clause_id);
    delete_clause(clause_id);
  }
}

/**
 * @brief Prepares the data structure that stores deletions to receive the
 *        next deletion line.
 * 
 * In the spirit of accepting non-standard input, `lsr-check` allows LSR
 * deletion "lines" to span multiple actual deletion lines, so the caller
 * should ensure that `prepare_deletions()` is not called before parsing
 * the next *deletion* line, but rather the next *batch* of deletion lines.
 */
static void prepare_deletions_for_next_deletion_line(void) {
  if (p_strategy == PS_EAGER) {
    // Cap off any deletions accrued before this new addition line,
    // then fill in any gaps of the skipped IDs, where there aren't any dels.
    ra_commit_range(&deletions);
    ra_commit_empty_ranges_until(&deletions, current_line + 1);
  } else {
    delete_stored_clauses();
    ra_reset(&deletions);
  }
}

/**
 * @brief Processes a clause ID during parsing for deletion.
 * 
 * During streaming, we delete clauses as we go. When eagerly parsing,
 * we store the clause IDs for later.
 * 
 * @param clause_id The clause to be deleted, in 1-indexed (DIMACS) form.
 */
static void store_deletion(srid_t clause_id) {
  // NOTE: the OOB check checks that 0 <= clause_id <= formula_size,
  //       and in this case, `clause_id` is 1-indexed.
  err_if_clause_out_of_bounds(clause_id, "store_deletion");
  clause_id = FROM_DIMACS_CLAUSE(clause_id);
  ra_insert_srid_elt(&deletions, clause_id); 
}

/** 
 * @brief Inserts a clause ID hint into the hints data structure.
 * 
 * When we insert the ID, we keep it 1-indexed, so we can still tell
 * where the RAT hint groups begin. (Negative IDs indicate the start
 * of a new hint group.)
 * 
 * @param clause_id The 1-indexed clause ID (in DIMACS form).
 *                  Must not be the value `0`.
 */
static void insert_hint(srid_t clause_id) {
  srid_t id = CLAUSE_ABS(clause_id); // 1-indexed, non-negative
  srid_t current_line_id = LINE_ID_FROM_LINE_NUM(current_line); // 1-indexed

  // Generally, a clause hint is invalid if the clause ID is out of bounds.
  // The one exception is if `id` is the ID of the current line;
  // in SR proofs, the current clause's ID may start a new hint group (-),
  // but cannot appear as a unit-propagation hint (+),
  // since its negation has been added to the truth assignment
  // and is otherwise not yet a part of the formula.
  // This occurs when the SR substitution witness reduces but does not
  // satisfy the clause to be added, so we must check a UP refutation,
  // the same as any other RAT clause in the formula.
  FATAL_ERR_IF(id > current_line_id || (clause_id == current_line_id),
     LINE_AND_ID_FMT "Clause hint " SRID_FMT " is out of bounds.",
    num_parsed_lines, current_line_id, clause_id);   

  ra_insert_srid_elt(&hints, clause_id);

  // A negative clause ID marks the start of a new RAT hint group
  if (clause_id < 0) {
    increment_num_RAT_hint_groups(); 
  }
}

void dbg_print_lsr_hints(void) {
  srid_t *hints_iter = get_hints_start();
  srid_t *hints_end = get_hints_end();
  logc_raw("c Hints for line " SRID_FMT ": ", TO_DIMACS_LINE(current_line));
  for (; hints_iter < hints_end; hints_iter++) {
    srid_t hint = *hints_iter;
    logc_raw(SRID_FMT " ", hint);
  }
  logc_raw("0\n");
}

/**
 * @brief Allocates memory for LSR-specific data structures. If the parsing
 *        strategy is `EAGER`, this function also parses the entire file.
 * 
 * Requires that `parse_cnf()` has already been called.
 * 
 * Upon return, the `current_line` is set to 0.
 */
void prepare_lsr_check_data(void) {
  line_ids_alloc_size = num_cnf_clauses;
  line_ids = xcalloc(line_ids_alloc_size, sizeof(srid_t));

  lit_occ_init(&lit_occ);
  lit_occ_add_formula_with_clause_mappings(&lit_occ);

  if (p_strategy == PS_EAGER) {
    ra_init(&hints, num_cnf_clauses / 2, num_cnf_vars, sizeof(srid_t));
    ra_init(&deletions, num_cnf_clauses / 16, num_cnf_vars, sizeof(srid_t));

    line_num_RAT_hints_alloc_size = num_cnf_clauses;
    line_num_RAT_hints = xcalloc(line_num_RAT_hints_alloc_size, sizeof(uint)); 

    parse_entire_lsr_file();
  } else {
    ra_init(&hints, num_cnf_vars, 2, sizeof(srid_t));
    ra_init(&deletions, num_cnf_clauses / 16, 2, sizeof(srid_t));
  }

  current_line = 0;
}

/**
 * @brief Returns 1 if another LSR line exists to be checked or parsed.
 * 
 * When the parsing strategy is `PS_EAGER`, the `current_line` is compared
 * against the maximum line ID encountered during parsing. This function
 * assumes that the caller increments `current_line` after an addition
 * line is successfully checked.
 * 
 * When the parsing strategy is `PS_STREAMING`, the `lsr_file` stream is
 * read from until a new line of input is detected.
 */
int has_another_lsr_line(void) {
  if (p_strategy == PS_EAGER) {
    return LINE_ID_FROM_LINE_NUM(current_line) <= max_line_id;
  } else {
    return has_another_line(lsr_file);
  }
}

/**
 * @brief Prepares data structures and values to parse or check the next line.
 * 
 * When the parsing strategy is `PS_EAGER`, stored deletion lines are processed
 * (and clauses are deleted from the formula) until an addition line is
 * found. On return, the `current_line` is set to the next addition line
 * to check. If the line is an addition, then `new_clause_size` is set to the
 * size of the next candidate clause.
 * 
 * When the parsing strategy is `PS_STREAMING`, a new LSR line is parsed.
 * 
 * @return The line type (`ADDITION_LINE` or `DELETION_LINE`).
 */
line_type_t prepare_next_lsr_line(void) {
  if (p_strategy == PS_EAGER) {
    // Process deletions until we have an addition line
    // Deletions are 1-indexed, but for any ID, deletions follow addition lines
    // So we first handle the deletion based the new `current_line`
    // (from `mark_clause_as_checked()`), but due to the 1-indexing,
    // this actually handles the deletions following the previous line
    srid_t clause_id;
    current_line--;
    do {
      current_line++;
      delete_stored_clauses();
      clause_id = CLAUSE_ID_FROM_LINE_NUM(current_line);
    } while (is_clause_deleted(clause_id));
    new_clause_size = get_clause_size(clause_id);
    return ADDITION_LINE;
  } else {
    return parse_lsr_line();
  }
}

/**
 * @brief Process any deletions that come after the final addition line.
 * 
 * Trailing deletions are only processed if the proof doesn't derive UNSAT.
 * In this case, we still want to ensure that any trailing deletions delete
 * valid clauses. Call this function once all addition lines have been checked.
 */
void process_trailing_deletions(void) {
  if (p_strategy == PS_EAGER) {
    for (srid_t i = current_line; i < deletions.indexes_size; i++) {
      delete_stored_clauses();
    }
  } else {
    delete_stored_clauses();
  }
}

/**
 * @brief Parses the next LSR line and stores/processes the data according
 *        to the current parsing strategy. Returns either `DELETION_LINE`
 *        or `ADDITION_LINE`.
 * 
 * If the parsing strategy is `PS_EAGER`, we store the candidate redundant
 * clauses in the CNF `lits_db` database, the hints in `hints`, any
 * substitution witness in `witnesses`, and deletion lines in `deletions`.
 * 
 * If the parsing strategy is `PS_STREAMING`, we store the clause like normal,
 * but we reset `hints` and `witnesses` to clear the previous line's data.
 * This way, we reduce our memory overhead and benefit from caching.
 */
line_type_t parse_lsr_line(void) {
  num_parsed_lines++;
  srid_t line_id, clause_id;
  line_type_t line_type = read_lsr_line_start(lsr_file, &line_id);
  current_line = LINE_NUM_FROM_LINE_ID(line_id); // Convert out of DIMACS
  switch (line_type) {
    case DELETION_LINE:
      // Ensure that the line ID is (non-strictly) monotonically increasing.
      // It is allowed for the first deletion line(s) to "point into" the CNF.
      FATAL_ERR_IF(line_id < max_line_id,
        "Deletion line ID (" SRID_FMT ") decreases.", line_id);
      max_line_id = line_id;

      // We "1-index" deletion lines to account for a starting deletion line
      srid_t deletion_line_num = MAX(0, TO_DIMACS_LINE(current_line));

      // Cap off empty deletion lines until we reach the current line
      if (p_strategy == PS_EAGER) {
        ra_commit_empty_ranges_until(&deletions, deletion_line_num);
      }

      // The deletion line ends when we encounter a 0.
      // The deletions get processed when we parse the next addition line.
      // See `prepare_deletions_for_next_deletion_line()`.
      while ((clause_id = read_clause_id(lsr_file)) != 0) {
        store_deletion(clause_id); 
      }

      break;
    case ADDITION_LINE:
      // Ensure that the clause's line ID is strictly monotonically increasing.
      // Because `max_line_id` starts at 0, we include the initial CNF clauses.
      FATAL_ERR_IF(line_id <= MAX(num_cnf_clauses, max_line_id),
        "Addition line ID (" SRID_FMT ") doesn't increase.", line_id);
      max_line_id = line_id;
      store_line_num(num_parsed_lines);

      // Create deleted (empty) clauses until the formula size catches up
      while (formula_size < max_line_id - 1) {
        commit_and_delete_clause();
      }

      parse_sr_clause_and_witness(lsr_file, current_line);
      prepare_deletions_for_next_deletion_line();

      // Parse the UP hints, keeping the clause IDs as-is so we can tell
      // where the RAT hint groups start (i.e. with negative clause IDs)
      prepare_hints_for_next_addition_line();
      while ((clause_id = read_clause_id(lsr_file)) != 0) {
        insert_hint(clause_id);
      }

      ra_commit_range(&hints);
      break;
    default: log_fatal_err("Invalid line type: %d", line_type);
  }

  return line_type;
}

/**
 * @brief Parses the entire LSR file and stores the data accordingly.
 * 
 * Call only if the parsing strategy is `PS_EAGER`.
 * 
 * Upon return, the `lsr_file` is closed, and `current_line` is set to
 * the final line number parsed. Callers may want to set this variable back
 * to 0 before starting proof checking.
 */
void parse_entire_lsr_file(void) {
  FATAL_ERR_IF(p_strategy != PS_EAGER,
    "To parse the entire LSR file eagerly, the p_strategy must be EAGER.");

  timer_record(&timer, TIMER_LOCAL);

  int detected_empty_clause = 0;
  while (has_another_line(lsr_file)) {
    parse_lsr_line();
    
    // Stop parsing the file if we find the empty clause
    if (new_clause_size == 0) {
      detected_empty_clause = 1;
      break;
    }
  }
 
  close_and_unlink_proof_file(lsr_file, cli.lsr_file_path);

  // Just in case, commit the hints and deletions
  ra_commit_range(&hints);
  ra_commit_range(&deletions);

  // We should check no more clauses than we currently have in the formula.
  // This might result in a *smaller* max_line_id than when recorded during
  // parsing, since trailing deletion lines can have larger line IDs.
  // Basically, `max_line_id` means `max_clause_id`.
  max_line_id = formula_size;
  
  if (detected_empty_clause) {
    logc("Detected the empty clause on line " SRID_FMT ".",
        TO_DIMACS_LINE(current_line));
  }

  logc("Parsed " SRID_FMT " proof lines.", TO_DIMACS_LINE(current_line));
  timer_print_elapsed(&timer, TIMER_LOCAL, "Parsing the LSR proof");
}
