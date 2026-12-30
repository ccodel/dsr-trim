/**
 * @file global_data.c
 * @brief Global functions and data used in SR proof labeling, trimming, and checking.
 * 
 * @author Cayden Codel (ccodel@andrew.cmu.edu)
 * @date 2024-02-10
 */

#include <stdlib.h>
#include <stdio.h>
#include <string.h>

#include "xmalloc.h"
#include "global_data.h"
#include "lit_occ.h"
#include "logger.h"

/** Determines if the sign bit is set to mark a deleted clause. */
#define IS_DELETED_CLAUSE(x)      ((x) & SRID_MSB)

/** Removes the sign bit from the clause index value to remove deletion info. */
#define CLAUSE_IDX(x)             ((srid_t) ((x) & (~SRID_MSB)))

/** Sets the sign bit for the clause index value to logically delete it. */
#define DELETE_CLAUSE(x)          ((srid_t) ((x) | SRID_MSB))

#define DELETION_GC_NUMER           (1)
#define DELETION_GC_DENOM           (4)

////////////////////////////////////////////////////////////////////////////////

parsing_strategy_t p_strategy = PS_EAGER;

int *lits_db = NULL;
srid_t lits_db_size = 0;
srid_t lits_db_alloc_size = 0;

/** The total number of literals that have been "deleted" from the literal database.
 *  Cleared during `delete_clause` when the deletion percentage clears a certain threshold.
 * 
 *  As the checker/trimmer consumes the SR proof/certificate, it will delete clauses.
 *  The deletions are marked by setting the most-significant bit of the entries
 *  in `formula`, so the memory in `lits_db` is not actually freed (as it might 
 *  if lits_db were instead a 2D array, rather than a flat 1D array). As a result,
 *  the sizes of the deleted clauses are accumulated here. When a threshold is
 *  reached, the literals in `lits_db` are shifted down to overwrite the "deleted"
 *  literals. The indexes in `formula` are updated to reflect the new positions.
 */
static srid_t lits_db_deleted_size = 0;

srid_t *formula = NULL;
srid_t formula_size = 0;
srid_t formula_alloc_size = 0;

srid_t num_cnf_clauses;
int num_cnf_vars;

ullong *alpha = NULL;
ullong *subst_generations = NULL;
int *subst_mappings = NULL;
int alpha_subst_alloc_size = 0;
ullong alpha_generation = 0;
ullong subst_generation = 0;

range_array_t witnesses;

uint new_clause_size = 0;
int max_var = -1;
int derived_empty_clause = 0;

////////////////////////////////////////////////////////////////////////////////

int intcmp(const void *a, const void *b) {
  return (*(int*)a - *(int*)b); 
}

int absintcmp(const void *a, const void *b) {
  int ia = *(int*)a;
  int ib = *(int*)b;
  return (abs(ia) - abs(ib)); 
}

int llongcmp(const void *a, const void *b) {
  llong ia = *(llong*)a;
  llong ib = *(llong*)b;
  return (ia > ib) - (ia < ib);
}

int absllongcmp(const void *a, const void *b) {
  llong ia = *(llong*)a;
  llong ib = *(llong*)b;
  llong aa = llabs(ia);
  llong ab = llabs(ib);
  return (aa > ab) - (aa < ab);
}

void init_global_data(void) {
  lits_db_alloc_size = MAX(num_cnf_clauses * 4, INIT_ARR_SIZE);
  formula_alloc_size = MAX(num_cnf_clauses * 2, INIT_ARR_SIZE);
  alpha_subst_alloc_size = MAX(num_cnf_vars * 4, INIT_ARR_SIZE);
  max_var = MAX(0, num_cnf_vars - 1);

  lits_db_size = 0;
  formula_size = 0;

  lits_db = xmalloc(lits_db_alloc_size * sizeof(int));
  formula = xmalloc(formula_alloc_size * sizeof(srid_t));
  formula[0] = 0;

  alpha = xcalloc(alpha_subst_alloc_size, sizeof(ullong));
  subst_generations = xcalloc(alpha_subst_alloc_size, sizeof(ullong));
  subst_mappings = xmalloc(alpha_subst_alloc_size * sizeof(int));

  switch (p_strategy) {
    case PS_EAGER:
      // When eagerly parsing, we want a good amount of pre-allocated memory
      ra_init(&witnesses, lits_db_alloc_size, formula_alloc_size, sizeof(int));
      break;
    case PS_STREAMING:
      // When streaming, we only store a single witness at a time.
      // The size of the witness is roughly bounded by the number of variables.
      ra_init(&witnesses, MAX(num_cnf_vars, INIT_ARR_SIZE), 2, sizeof(int));
      break;
    default: log_fatal_err("Unknown parsing strategy: %d.", p_strategy);
  }
}

/**
 * @brief Prints the result of proof checking.
 * 
 * If the empty clause was derived and `derived_empty_clause` was set,
 * then the proof has been `VERIFIED UNSAT`. Otherwise, (assuming forwards
 * proof checking), the proof is `VALID`.
 * 
 * The result is printed regardless of the verbosity level, but other
 * comments explaining the result can be suppressed with the `-q` flag.
 */
void print_proof_checking_result(void) {
  if (derived_empty_clause) {
    log_raw(VL_QUIET, "s VERIFIED UNSAT\n");
  } else {
    log_raw(VL_QUIET, "s VALID\n");
    logc("A valid proof, without an empty clause.");
  }
}

// Returns the number of unassigned literals if not satisfied, -1 if satisfied.
int peval_clause_under_alpha(srid_t clause_index) {
  err_if_clause_is_deleted(clause_index, "peval_clause_under_alpha");

  int *clause_iter = get_clause_start_unsafe(clause_index);
  int *clause_end = get_clause_end(clause_index);
  int num_unassigned = 0;
  for (; clause_iter < clause_end; clause_iter++) {
    int lit = *clause_iter;
    peval_t peval_lit = peval_lit_under_alpha(lit);
    switch (peval_lit) {
      case TT: return -1;
      case UNASSIGNED: num_unassigned++; break;
      case FF: break;
      default: log_fatal_err("Bad peval for lit %d and clause " SRID_FMT ".",
          TO_DIMACS_LIT(lit), TO_DIMACS_CLAUSE(clause_index));
    }
  }

  return num_unassigned;
}

static void set_mapping_for_subst(int lit, int lit_mapping) {
  FATAL_ERR_IF(lit < 0 || lit_mapping < SUBST_FF,
    "set_mapping_for_subst(): tried to map %d to %d", lit, lit_mapping);
  int var = VAR_FROM_LIT(lit);
  subst_generations[var] = subst_generation;
  // Negates the mapping if the original `lit` is negated
  subst_mappings[var] = lit_mapping ^ IS_NEG_LIT(lit);
}

/**
 * @brief Inserts a literal into the literal database, adjusts `max_var`,
 *        and increments the `new_clause_size`.
 * 
 * In addition, this function updates `max_var` and allocates data structures
 * that depend on `max_var` for their allocation size, if necessary.
 * 
 * @param lit The 0-indexed, non-DIMACS literal to insert.
 */
void insert_lit(int lit) {
  // Insert the literal into the literal database
  INSERT_ARR_ELT_CONCAT(lits_db, sizeof(int), lit);
  new_clause_size++;

  // Resize the other var-indexed arrays if new max would exceed allocated size
  int var = VAR_FROM_LIT(lit);
  max_var = MAX(max_var, var);
  if (max_var >= alpha_subst_alloc_size) {
    int old_size = alpha_subst_alloc_size;

    alpha_subst_alloc_size = RESIZE(max_var);
    alpha = xrecalloc(alpha, old_size * sizeof(ullong),
      alpha_subst_alloc_size * sizeof(ullong));
    subst_generations = xrecalloc(subst_generations, old_size * sizeof(ullong),
      alpha_subst_alloc_size * sizeof(ullong));
    subst_mappings = xrealloc(subst_mappings,
      alpha_subst_alloc_size * sizeof(int));
  }
}

/**
 * @brief Inserts a literal into the current witness.
 * 
 * Throws an error if the literal's variable exceeds `max_var`.
 * The `line_num` variable is used for debugging purposes only.
 * 
 * @param lit The 0-indexed, non-DIMACS literal to add to the witness.
 */
void insert_witness_lit(int lit, srid_t line_num) {
  FATAL_ERR_IF(VAR_FROM_LIT(lit) > max_var,
    "[line " SRID_FMT "] Var %d out of range.",
    TO_DIMACS_LINE(line_num), VAR_FROM_LIT(lit));
  ra_insert_int_elt(&witnesses, lit);
}

/** @brief Commits the current set of uncommitted literals to a new 
 * formula clause.
 * 
 * This function officially adds the set of uncommitted literals that
 * were added via `insert_lit()` or `insert_lit_no_first_last_update()`
 * to the formula by increasing the `formula_size` by 1 and adding an index
 * "pointer" to the next set of uncommitted literals.
 * 
 * The function resizes the `formula` array containing the clause index
 * pointers if the array is too small.
 */
void commit_clause(void) {
  // We increment formula_size first to ensure that one past the last entry is allocated
  // We use this to store the clause_index for the incoming clause
  formula_size++;  // Cap off the current clause and prepare the next one
  RESIZE_ARR(formula, formula_alloc_size, formula_size, sizeof(srid_t));
  formula[formula_size] = lits_db_size;
}

void commit_and_delete_clause(void) {
  commit_clause();
  delete_clause(formula_size - 1);
}

static inline void gc_lits_db(void) {
  // Don't garbage collect unless we've deleted enough literals
  if (lits_db_deleted_size * DELETION_GC_DENOM
        <= lits_db_size * DELETION_GC_NUMER) return;

  srid_t insert_index = 0;
  srid_t clause_idx;
  srid_t next_clause_idx = formula[0]; // First loop takes value of next_clause_ptr
  for (srid_t i = 0; i < formula_size; i++) {
    clause_idx = next_clause_idx;
    next_clause_idx = formula[i + 1]; // Lemma: allowed, b/c one past is allocated

    if (IS_DELETED_CLAUSE(clause_idx)) {
      // Put the deleted clause's pointer at the insert index, but keep it deleted
      // That way, the previous clause still knows its size
      formula[i] = DELETE_CLAUSE(insert_index);
    } else {
      if (insert_index == clause_idx) {
        insert_index = CLAUSE_IDX(next_clause_idx); // No moving, bump up insert index
      } else {
        // Move the literals down and update formula clause pointer
        formula[i] = insert_index;
        srid_t size = CLAUSE_IDX(next_clause_idx) - clause_idx;
        memmove(lits_db + insert_index, lits_db + clause_idx, size * sizeof(int));
        insert_index += size;
      }
    }
  }

  // Finally, update the place to put a new clause, moving "pending" literals if any
  // Lemma: the final clause is not deleted
  clause_idx = next_clause_idx;
  formula[formula_size] = insert_index;
  srid_t size = lits_db_size - clause_idx;
  memmove(lits_db + insert_index, lits_db + clause_idx, size * sizeof(int));
  lits_db_size = insert_index + size;
  lits_db_deleted_size = 0;
}

void soft_delete_clause(srid_t clause_index) {
  err_if_clause_out_of_bounds(clause_index, "soft_delete_clause");
  srid_t clause_ptr = formula[clause_index];
  err_if_clause_is_deleted(clause_index, "soft_delete_clause");
  formula[clause_index] = DELETE_CLAUSE(clause_ptr);
}

void soft_undelete_clause(srid_t clause_index) {
  err_if_clause_out_of_bounds(clause_index, "soft_undelete_clause");
  srid_t clause_ptr = formula[clause_index];
  err_if_clause_is_not_deleted(clause_index, "soft_undelete_clause");
  formula[clause_index] = CLAUSE_IDX(clause_ptr); 
}

void delete_clause(srid_t clause_index) {
  err_if_clause_out_of_bounds(clause_index, "delete_clause");
  srid_t clause_ptr = formula[clause_index];
  err_if_clause_is_deleted(clause_index, "delete_clause");
  srid_t next_clause_ptr = CLAUSE_IDX(formula[clause_index + 1]);

  // TODO: Could break if delete clause just added(?)
  lits_db_deleted_size += next_clause_ptr - clause_ptr;
  formula[clause_index] = DELETE_CLAUSE(clause_ptr);
  gc_lits_db(); // If we deleted enough from `lits_db`, garbage collect
}

/**
 * @brief Sorts the literals in the uncommitted, newly-parsed clause,
 *        removes duplicates, and checks for tautologies.
 * 
 * This function sorts the literals of the new clause in increasing order
 * of magnitude, removes duplicate literals, and detects if the clause
 * is a tautology. The `new_clause_size` is updated to reflect the number
 * of distinct literals.
 * 
 * Assumes the caller has set `new_clause_size` to the correct number
 * of uncommitted literals. If the caller uses `insert_lit()`, then
 * this handled automatically, as long as `new_clause_size` was set to
 * `0` before parsing a new clause.
 * 
 * If `1` is returned, then the clause may not be deduplicated, but
 * all distinct literals will still be present and sorted. The value of
 * `new_clause_size` will be unaffected.
 * 
 * @param is_sr `1` if the first literal (i.e., the pivot) should be
 *              fixed in the 0th position, regardless of its value.
 * @return `1` if the clause is a tautology, and `0` otherwise.
 */
static int sort_and_dedup_new_clause(int is_sr) {
  // Units and the empty clause are already sorted and cannot be tautologies
  // Also, `qsort()` has undefined behavior on 0 or 1 elements
  // (Or rather, I ran into some trouble at very low sizes in `dsr-trim`)
  if (new_clause_size <= 1) {
    return 0;
  }

  /* 
   * We now sort the literals of the clause in increasing order of magnitude,
   * which standardizes the representation of the clause. Sorting the literals
   * in this fashion also lets us efficiently detect duplicated literals
   * and whether the clause is a tautology.
   * 
   * In almost all cases, clauses will not be tautologies and won't
   * contain duplicated literals, but we do this check to be safe.
   * Certainly when it comes to efficient RAT proof checking, we want
   * to have an accurate count of how many times each literal occurs.
   * See `lsr-check.c` for more information.
   * 
   * As for why we especially want to check for tautologies:
   * When it comes to proof checking, tautological clauses are useless, and
   * so the caller might want to ignore tautologies, or reject CNF formulas
   * that contain tautologies.
   * 
   * The way we remove duplicate literals is somewhat complicated.
   * After sorting, we move a read pointer over the clause. Any time we
   * find a duplicate literal, we skip it, and we write subsequent literals
   * to a `write_ptr` that lags behind the read pointer. This is an in-place
   * version of looping over one array and writing valid elements to a
   * second array, ignoring invalid elements.
   */

  int *read_ptr = get_clause_start(formula_size) + is_sr;
  int *write_ptr = read_ptr + 1; // First literal is always in the correct spot
  int negated_pivot = (is_sr) ? NEGATE_LIT(read_ptr[-1]) : -1;

  // Edge case: binary SR clauses. Check if the second literal causes tautology
  if (is_sr && new_clause_size == 2) {
    return (read_ptr[0] == negated_pivot);
  }

  qsort(read_ptr, new_clause_size - is_sr, sizeof(int), absintcmp);

  // If we are sorting an SR clause, we need to keep the pivot in mind.
  // The SR parser should never place two copies of the pivot in the clause,
  // but we could have a tautology on the pivot.

  int skipped_lits = 0;
  int prev_lit;
  int lit = read_ptr[0];

  // Since the loop below does all adjacent comparisons, we add a special
  // check for the very first literal after the pivot
  if (is_sr && lit == negated_pivot) {
    return 1;
  }

  // Loop over the literals and compare adjacent literals
  // If the literals are the same, don't increment the write pointer
  // If the literals are negations, then we have a tautology
  uint comparisons_to_make = new_clause_size - (1 + is_sr);
  for (uint i = 0; i < comparisons_to_make; i++) {
    prev_lit = lit;
    read_ptr++;
    lit = *read_ptr;

    if (prev_lit == lit) {
      skipped_lits++;
    } else if (prev_lit == NEGATE_LIT(lit) || (is_sr && lit == negated_pivot)) {
      return 1;
    } else {
      // Only write a literal if the write pointer has lagged behind
      // Otherwise, writing `lit` is a no-op, as it would write in-place
      if (skipped_lits > 0) {
        *write_ptr = lit;
      }

      write_ptr++;
    }
  }

  new_clause_size -= skipped_lits;
  lits_db_size -= skipped_lits;
  return 0;
}

// Sorts and deduplicates a new uncommitted CNF clause.
// See `sort_and_dedup_new_clause()` in `global_data.c`.
inline int sort_and_dedup_new_cnf_clause(void) {
  return sort_and_dedup_new_clause(0);
}

// Sorts and deduplicates a new uncommitted SR clause.
// Keeps the first literal (i.e., the pivot) in place and sorts the rest.
// See `sort_and_dedup_new_clause()` in `global_data.c`.
inline int sort_and_dedup_new_sr_clause(void) {
  return sort_and_dedup_new_clause(1);
}


/**
 * @brief Scrubs the existence of any clause after `clause_index`, instead
 *        making the clause after be the empty clause.
 * 
 * An `EAGER` parsing strategy might parse more clauses than are needed to
 * derive the empty clause, so to maintain data structure invariants
 * regarding `formula_size` etc., this function discards any clauses above
 * `clause_index`, and then caps the formula with the empty clause.
 * 
 * @param clause_index The highest clause index to keep in the formula.
 */
void discard_formula_after_clause(srid_t clause_index) {
  FATAL_ERR_IF(clause_index >= formula_size,
    "Cannot discard the formula after out-of-bounds clause " SRID_FMT ".",
    TO_DIMACS_CLAUSE(clause_index));

  lits_db_size = formula[clause_index + 1];
  formula_size = clause_index + 2;
  formula[clause_index + 2] = lits_db_size;
}

inline int *get_witness_start(srid_t line_num) {
  if (p_strategy == PS_EAGER) {
    return ((int *) ra_get_range_start(&witnesses, line_num));
  } else {
    return ((int *) ra_get_range_start(&witnesses, 0));
  }
}

inline int *get_witness_end(srid_t line_num) {
  if (p_strategy == PS_EAGER) {
    return ((int *) ra_get_range_start(&witnesses, line_num + 1));
  } else {
    return ((int *) ra_get_range_start(&witnesses, 1));
  }
}

inline int get_witness_size(srid_t line_num) {
  return (int) (get_witness_end(line_num) - get_witness_start(line_num));
}

// Expands the min/max clause range `fl` to include the range for `lit`.
static void add_fl_for_lit(int lit, lit_occ_t *lc, fl_clause_t *fl) {
  fl_clause_t *lit_fl = get_first_last_clause_for_lit(lc, lit);
  if (lit_fl != NULL && lit_fl->first_clause != -1) {
    fl->first_clause = MIN(fl->first_clause, lit_fl->first_clause); 
    fl->last_clause = MAX(fl->last_clause, lit_fl->last_clause);
  }
}

static inline void err_if_already_in_subst(int lit, srid_t line_num) {
  FATAL_ERR_IF(subst_generations[VAR_FROM_LIT(lit)] == subst_generation,
    "[line " SRID_FMT "] Literal %d in witness was already set.",
    LINE_ID_FROM_LINE_NUM(line_num), TO_DIMACS_LIT(lit));
}

/**
 * @brief Moves the substitution mappings into `subst`.
 * 
 * @param line_id The 0-indexed line ID of the substitution witness.
 *  If the parsing strategy is `PS_EAGER`, this ID corresponds to the
 *  range array index in `witnesses`. Otherwise, the line ID is ignored.
 */
void assume_subst(srid_t line_num) {
  int *iter = get_witness_start(line_num);
  int *end = get_witness_end(line_num);
  int pivot = DEREF_AND_INC(iter);
  set_mapping_for_subst(pivot, SUBST_TT);

  // PR portion: set each literal to true
  while (iter < end) {
    int lit = DEREF_AND_INC(iter);
    if (lit == WITNESS_TERM) return;
    if (lit == pivot) break;
    err_if_already_in_subst(lit, line_num);
    set_mapping_for_subst(lit, SUBST_TT);
  }

  int pivot_var = VAR_FROM_LIT(pivot);

  // SR portion: map each literal l -> m
  while (iter < end) {
    int lit = DEREF_AND_INC(iter);
    if (lit == WITNESS_TERM) return;
    int mapped_lit = DEREF_AND_INC(iter);

    // Special case: only the pivot is allowed to re-map itself.
    if (VAR_FROM_LIT(lit) != pivot_var) {
      err_if_already_in_subst(lit, line_num);
    }

    set_mapping_for_subst(lit, mapped_lit);
  }
}

/**
 * @brief Sets the witness to be the single DRAT pivot.
 * 
 * More efficient than calling `assume_subst()` when the witness
 * is for a DRAT line.
 */
void assume_pivot_subst(int pivot) {
  set_mapping_for_subst(pivot, SUBST_TT);
}

/**
 * @brief Store the first/last range of clauses for the substitution in `fl`.
 * 
 * To minimize the number of reduced clauses to check during SR checking,
 * we compute the range of clauses reduced by the substitution.
 * For each literal perturbed by the witness, we add its range of affected
 * clauses to `fl`.
 * 
 * This function does NOT require that `assume_subst()` has been called.
 * Instead, it pulls directly from the stored witness.
 * However, it skips a validity check that `assume_subst()` does perform.
 * 
 * @param lc The literal occurrence data for the formula.
 * @param[out] fl The place to write min/max clause to check. 
 */
void get_fl_clause_for_subst(srid_t line_num, lit_occ_t *lc, fl_clause_t *fl) {
  fl->first_clause = CLAUSE_ID_FROM_LINE_NUM(line_num) - 1;
  fl->last_clause = 0;

  int *iter = get_witness_start(line_num);
  int *end = get_witness_end(line_num);
  int pivot = DEREF_AND_INC(iter);
  int pivot_fl_to_add = 1; // By default, the pivot is mapped to TT

  // PR portion: only clauses containing the negated literal are reduced
  while (iter < end) {
    int lit = DEREF_AND_INC(iter);
    if (lit == WITNESS_TERM) goto add_pivot;
    if (lit == pivot) break;
    add_fl_for_lit(NEGATE_LIT(lit), lc, fl);
  }

  // SR portion: clauses containing the literal or its negation are reduced
  while (iter < end) {
    int lit = DEREF_AND_INC(iter);
    if (lit == WITNESS_TERM) break;
    iter++; // Skip the mapped literal

    // Special case: record the mapping for the pivot
    if (VAR_FROM_LIT(lit) == VAR_FROM_LIT(pivot)) {
      if (lit == iter[-1]) { // Note the `iter++` above
        pivot_fl_to_add = 0; // Mapped to itself, no effect
      } else {
        pivot_fl_to_add = 2; // Mapped to a distinct literal
      }
    } else {
      add_fl_for_lit(lit, lc, fl);
      add_fl_for_lit(NEGATE_LIT(lit), lc, fl);
    }
  }

  add_pivot:
  // Handle the pivot's contribution, depending on its mapping.
  // If the pivot is mapped to itself, then it has no effect on clauses.
  switch (pivot_fl_to_add) {
    case 2: add_fl_for_lit(pivot, lc, fl); // Fallthrough
    case 1: add_fl_for_lit(NEGATE_LIT(pivot), lc, fl); break;
    default: break;
  }
}

srid_t count_occs_for_subst(srid_t line_num, lit_occ_t *lc) {
  int *iter = get_witness_start(line_num);
  int *end = get_witness_end(line_num);
  int pivot = DEREF_AND_INC(iter);
  int pivot_occ_to_add = 1; // By default, the pivot is mapped to TT
  srid_t occs = 0; // Add the pivot's occurrences at the end

  // PR portion: only clauses containing the negated literal are reduced
  while (iter < end) {
    int lit = DEREF_AND_INC(iter);
    if (lit == WITNESS_TERM) goto add_pivot;
    if (lit == pivot) break;
    occs += get_lit_occurrences(lc, NEGATE_LIT(lit));
  }

  // SR portion: clauses containing the literal or its negation are reduced
  while (iter < end) {
    int lit = DEREF_AND_INC(iter);
    if (lit == WITNESS_TERM) break;
    int mapped_lit = DEREF_AND_INC(iter);

    // Special case: the pivot
    if (VAR_FROM_LIT(lit) == VAR_FROM_LIT(pivot)) {
      if (lit == mapped_lit) {
        pivot_occ_to_add = 0; // Mapped to itself, no effect
      } else {
        pivot_occ_to_add = 2; // Mapped to a distinct literal
      }
    } else if (lit != mapped_lit) {
      occs += get_lit_occurrences(lc, lit);
      occs += get_lit_occurrences(lc, NEGATE_LIT(lit));
    }
  }

  add_pivot:
  switch (pivot_occ_to_add) {
    case 2: occs += get_lit_occurrences(lc, pivot); // Fallthrough
    case 1: occs += get_lit_occurrences(lc, NEGATE_LIT(pivot)); break;
    default: break;
  }

  return occs;
}

// Returns the `pivot` literal of the clause (if nonempty), or `-1` if empty.
int assume_negated_clause(srid_t clause_index, ullong gen) {
  err_if_clause_out_of_bounds(clause_index, "assume_negated_clause");

  int *clause_iter = get_clause_start_unsafe(clause_index);
  int *clause_end = get_clause_end(clause_index);

  // Only store the pivot if the clause is nonempty
  int pivot = (clause_iter != clause_end) ? clause_iter[0] : -1;

  for (; clause_iter < clause_end; clause_iter++) {
    int lit = *clause_iter;
    set_lit_for_alpha(NEGATE_LIT(lit), gen);
  }

  return pivot;
}

/**
 * @brief Assumes the negation of the current clause under the RAT pivot.
 * 
 * Used to more efficiently assume the negation of a clause under a DRAT
 * witness, which is given explicitly as the pivot argument.
 * 
 * @return `SATISFIED_OR_MUL` if satisfied by the pivot or by alpha, 0 otherwise.
 */
int assume_negated_clause_under_pivot(srid_t clause_index, ullong gen, int pivot) {
  err_if_clause_out_of_bounds(clause_index, "assume_neg_clause_under_pivot");

  int *clause_iter = get_clause_start_unsafe(clause_index);
  int *clause_end = get_clause_end(clause_index);
  for (; clause_iter < clause_end; clause_iter++) {
    int lit = *clause_iter;
    if (lit == pivot) return SATISFIED_OR_MUL;
    else if (NEGATE_LIT(lit) == pivot) continue;

    // Add unassigned literals to `alpha`
    int eval = peval_lit_under_alpha(lit);
    switch (eval) {
      case FF: break; // Ignore the literal
      case TT: return SATISFIED_OR_MUL;
      case UNASSIGNED: set_lit_for_alpha(NEGATE_LIT(lit), gen); break;
      default: log_fatal_err("Corrupted peval value: %d.", eval);
    }
  }

  return 0;
}

/**
 * @brief Assumes into the current truth assignment
 *        the negation of the clause when mapped under the substitution.
 * 
 * When performing a RAT check, we get to assume the negation of the RAT clause
 * `clause_index` (after mapping it under the current substitution)
 * into the current truth assignment. Syntactically, this looks like:
 * 
 *   `F /\ !C /\ !(D|s) |-1 \bot`
 * 
 * Note that since all CNF clauses are disjunctive, the negation of a clause
 * is the AND of the clause's negated unit literals.
 * 
 * To assume the negated mapped clause `D`, we loop through the literals of `D`
 * and map each literal `l` under the current substitution. We then add the
 * negation of the mapped literal to `alpha`.
 * 
 * If any literal evaluates to true under the substitution, or any mapped
 * literal evaluates to true under `alpha`, then `D` is either not
 * in `(F /\ C)|s` or it causes a trivial UP refutation, respectively.
 * Any mapped literal that evaluates to false under `alpha` is ignored,
 * since assuming it into `alpha` would have no effect.
 * 
 * @param clause_index The index of the clause to assume the negation of.
 * @param gen The generation/timestamp to set for assumed literals.
 * @return `SATISFIED_OR_MUL` if the clause is trivially satisfied/refuted,
 *         and `0` otherwise.
 */
int assume_negated_clause_under_subst(srid_t clause_index, ullong gen) {
  err_if_clause_out_of_bounds(clause_index, "assume_neg_clause_under_subst");
  
  int *clause_iter = get_clause_start_unsafe(clause_index);
  int *clause_end = get_clause_end(clause_index);
  for (; clause_iter < clause_end; clause_iter++) {
    int lit = *clause_iter;
    int mapped_lit = map_lit_under_subst(lit);
    switch (mapped_lit) {
      case SUBST_FF: break; // Ignore the literal
      case SUBST_TT: return SATISFIED_OR_MUL;
      default:;
        int mapped_eval = peval_lit_under_alpha(mapped_lit);
        switch (mapped_eval) {
          case FF: break; // Ignore the literal
          case TT: return SATISFIED_OR_MUL;
          case UNASSIGNED: set_lit_for_alpha(NEGATE_LIT(mapped_lit), gen); break;
          default: log_fatal_err("Corrupted peval value: %d.", mapped_eval);
        }
    }
  }

  return 0;
}

// Evaluate the clause under the substitution.
// A return value of `SATISFIED_OR_MUL` means the clause is satisfied only.
int reduce_clause_under_subst(srid_t clause_index) {
  err_if_clause_is_deleted(clause_index, "reduce_clause_under_subst");

  int *iter = get_clause_start_unsafe(clause_index);
  int *end = get_clause_end(clause_index);
  int clause_size = end - iter;
  uint id_mapped_lits = 0;
  uint falsified_lits = 0;

  // Evaluate the literals under the substitution first
  // If the witness is a substitution, tautologies can be produced. But we don't
  // report those here, because when the clause is assumed into alpha, one of
  // the two literals will either be true, or assumed fresh and set the other to true.
  for (; iter < end; iter++) {
    int lit = *iter;
    int mapped_lit = map_lit_under_subst(lit);
    switch (mapped_lit) {
      case SUBST_TT:
        return SATISFIED_OR_MUL;
      case SUBST_FF:
        falsified_lits++;
        break;
      default:
        if (mapped_lit == lit) {
          id_mapped_lits++;
        }
        break;
    }
  }

  if (falsified_lits == clause_size) {
    return CONTRADICTION;
  } else if (id_mapped_lits == clause_size) {
    return NOT_REDUCED;
  } else {
    return REDUCED;
  }
}

/**
 * @brief Reduces the clause under the substitution, while also counting
 *        the number of times each literal is reduced by the witness.
 * 
 * This helps implement a trick for LSR proof checking, where by counting
 * the number of times a literal is reduced by a clause in any negative
 * clause hint, we can prove that no other formula clause needs to be checked.
 * 
 * @param occs A non-NULL pointer to a counter that gets incremented by this function.
 * @return The result of evaluating the clause under the substitution.
 *         This is the same as calling `reduce_clause_under_subst()`.
 */
int reduce_clause_under_subst_with_occs(srid_t clause_index, srid_t *occs) {
  FATAL_ERR_IF(occs == NULL, "r_c_u_s_w_occs(): NULL arg.");
  err_if_clause_is_deleted(clause_index, "reduce_clause_under_subst_with_occs");

  int *iter = get_clause_start_unsafe(clause_index);
  int *end = get_clause_end(clause_index);
  int clause_size = end - iter;
  int res = REDUCED;
  uint id_mapped_lits = 0;
  uint falsified_lits = 0;

  for (; iter < end; iter++) {
    int lit = *iter;
    int mapped_lit = map_lit_under_subst(lit);
    switch (mapped_lit) {
      case SUBST_TT:
        res = SATISFIED_OR_MUL;
        break;
      case SUBST_FF:
        falsified_lits++;
        *occs += 1;
        break;
      default:
        if (mapped_lit == lit) {
          id_mapped_lits++;
        } else {
          *occs += 1;
        }
        break;
    }
  }

  if (falsified_lits == clause_size) {
    return CONTRADICTION;
  } else if (id_mapped_lits == clause_size) {
    return NOT_REDUCED;
  } else {
    return res;
  }
}

int reduce_clause_under_pivot(srid_t clause_index, int pivot) {
  err_if_clause_is_deleted(clause_index, "reduce_clause_under_pivot");

  int *iter = get_clause_start_unsafe(clause_index);
  int *end = get_clause_end(clause_index);
  int clause_size = end - iter;
  int negated_pivot = NEGATE_LIT(pivot);

  for (; iter < end; iter++) {
    int lit = *iter;
    if (lit == pivot) {
      return SATISFIED_OR_MUL;
    } else if (lit == negated_pivot) {
      if (clause_size == 1) {
        return CONTRADICTION;
      } else {
        return REDUCED; 
      }
    }
  }

  return NOT_REDUCED;
}

static srid_t move_min_forward(int lit, srid_t first, srid_t last) {
  // Scan forward until we find a non-deleted clause containing lit
  for (++first; first < last; first++) {
    if (!is_clause_deleted(first)) {
      // Check the clause for the literal
      int *clause_ptr = get_clause_start_unsafe(first);
      int *end_ptr = get_clause_end(first);
      for (; clause_ptr < end_ptr; clause_ptr++) {
        if (*clause_ptr == lit) {
          return first;
        }
      }
    }
  }

  return (is_clause_deleted(last)) ? -1 : last;
}

static srid_t move_max_backward(int lit, srid_t first, srid_t last) {
  // Scan backward until we find a non-deleted clause containing lit
  for (--last; last > first; last--) {
    if (!is_clause_deleted(last)) {
      // Check the clause for the literal
      int *clause_ptr = get_clause_start_unsafe(last);
      int *end_ptr = get_clause_end(last);
      for (; clause_ptr < end_ptr; clause_ptr++) {
        if (*clause_ptr == lit) {
          return last;
        }
      }
    }
  }

  return first;
}

void dbg_print_clause(srid_t clause_index) {
  if (is_clause_deleted(clause_index)) return;

  int *clause_iter = get_clause_start(clause_index);
  int *clause_end = get_clause_end(clause_index);
  log_raw(VL_NORMAL, "[" SRID_FMT "] ", TO_DIMACS_CLAUSE(clause_index));
  for (; clause_iter < clause_end; clause_iter++) {
    log_raw(VL_NORMAL, "%d ", TO_DIMACS_LIT(*clause_iter));
  }
  log_raw(VL_NORMAL, "0\n"); 
}

void dbg_print_clause_under_alpha(srid_t clause_index) {
  log_raw(VL_NORMAL, "[" SRID_FMT "|a] ", TO_DIMACS_CLAUSE(clause_index));
  int *clause_iter = get_clause_start(clause_index);
  int *end = get_clause_end(clause_index);
  for (; clause_iter < end; clause_iter++) {
    int lit = *clause_iter;
    int mapped_lit = peval_lit_under_alpha(lit);
    switch (mapped_lit) {
      case TT: log_raw(VL_NORMAL, "TT "); break;
      case FF: log_raw(VL_NORMAL, "FF "); break;
      default: log_raw(VL_NORMAL, "%d ", TO_DIMACS_LIT(mapped_lit));
    }
  }
  log_raw(VL_NORMAL, "0\n");
}

void dbg_print_clause_under_subst(srid_t clause_index) {
  log_raw(VL_NORMAL, "[" SRID_FMT "|w] ", TO_DIMACS_CLAUSE(clause_index));
  int *clause_iter = get_clause_start(clause_index);
  int *end = get_clause_end(clause_index);
  for (; clause_iter < end; clause_iter++) {
    int lit = *clause_iter;
    int mapped_lit = map_lit_under_subst(lit);
    switch (mapped_lit) {
      case SUBST_TT: log_raw(VL_NORMAL, "TT "); break;
      case SUBST_FF: log_raw(VL_NORMAL, "FF "); break;
      default: log_raw(VL_NORMAL, "%d ", TO_DIMACS_LIT(mapped_lit));
    }
  }
  log_raw(VL_NORMAL, "0\n");
}

void dbg_print_formula(void) {
  for (srid_t c = 0; c < formula_size; c++) {
    dbg_print_clause(c);
  }
}

void dbg_print_assignment(void) {
  log_raw(VL_NORMAL, "[DBG] Current assignment: ");
  for (int i = 0; i <= max_var; i++) {
    switch (peval_lit_under_alpha(i * 2)) {
      case TT:
        log_raw(VL_NORMAL, "%d ", TO_DIMACS_LIT(i * 2));
        break;
      case FF:
        log_raw(VL_NORMAL, "%d ", TO_DIMACS_LIT((i * 2) + 1));
        break;
      default: break;
    }
  }
  log_raw(VL_NORMAL, "\n");
}

void dbg_print_subst(void) {
  log_raw(VL_NORMAL, "[DBG] Current substitution: ");
  // Do two passes to print the TT/FF first, then the mapped ones
  for (int i = 0; i <= max_var; i++) {
    int lit = i * 2;
    int mapped_lit = map_lit_under_subst(lit);
    switch (mapped_lit) {
      case SUBST_TT:
        log_raw(VL_NORMAL, "%d ", TO_DIMACS_LIT(lit));
        break;
      case SUBST_FF: 
        log_raw(VL_NORMAL, "%d ", TO_DIMACS_LIT(NEGATE_LIT(lit)));
        break;
      default: break;
    }
  }

  for (int i = 0; i <= max_var; i++) {
    int lit = i * 2;
    int mapped_lit = map_lit_under_subst(lit);
    switch (mapped_lit) {
      case SUBST_TT: break;
      case SUBST_FF: break;
      default:
        if (lit != mapped_lit) {
          // If the literals are swapped, print them once
          if (map_lit_under_subst(mapped_lit) == lit) {
            if (lit < mapped_lit) {
              log_raw(VL_NORMAL, "(%d %d) ",
                TO_DIMACS_LIT(lit), TO_DIMACS_LIT(mapped_lit));
            }
          } else {
            log_raw(VL_NORMAL, "(%d -> %d) ",
              TO_DIMACS_LIT(lit), TO_DIMACS_LIT(mapped_lit));
          }
        }
        break;
    }
  }

  log_raw(VL_NORMAL, "\n");
}

void dbg_print_witness(srid_t line_num) {
  int *witness_iter = get_witness_start(line_num);
  int *witness_end = get_witness_end(line_num);

  log_raw(VL_NORMAL, "[DBG] [line " SRID_FMT "] Witness: ", line_num + 1);
  for (; witness_iter < witness_end; witness_iter++) {
    int lit = *witness_iter;
    switch (lit) {
      case WITNESS_TERM: witness_iter = witness_end;          break;
      case SUBST_FF: log_raw(VL_NORMAL, "FF ");               break;
      case SUBST_TT: log_raw(VL_NORMAL, "TT ");               break;
      default: log_raw(VL_NORMAL, "%d ", TO_DIMACS_LIT(lit)); break;
    }
  }

  log_raw(VL_NORMAL, "0\n");
}
