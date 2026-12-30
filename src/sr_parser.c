/**
 * @file sr_parser.c
 * @brief Parser for SR certificate and LSR proof files.
 * 
 * @author Cayden Codel (ccodel@andrew.cmu.edu)
 * @date 2024-02-19
 */

#include <stdio.h>

#include "global_data.h"
#include "global_parsing.h"
#include "range_array.h"
#include "sr_parser.h"
#include "logger.h"

////////////////////////////////////////////////////////////////////////////////

void parse_sr_clause_and_witness(FILE *f, srid_t line_num) {
  // Reset the witness, keeping previously parsed ones if applicable
  if (p_strategy == PS_EAGER) {
    ra_commit_empty_ranges_until(&witnesses, line_num);
  } else {
    ra_reset(&witnesses);
  }

  new_clause_size = 0; // Reset this global variable

  // Parse a single literal and see if we have the empty clause
  int token = read_lit(f);
  if (token == 0) goto commit_and_return; // Go to the end of the function
  int pivot = FROM_DIMACS_LIT(token);
  insert_lit(pivot);

  // Read the rest of the clause, until we see a 0 or the pivot
  while ((token = read_lit(f)) != 0) {
    int lit = FROM_DIMACS_LIT(token);
    if (lit == pivot) break;
    insert_lit(lit);
  }

  // Always record the original pivot for a non-empty clause
  insert_witness_lit(pivot, line_num);

  // Parse the rest of the witness, if we read the pivot again
  if (token != 0) {
    // First phase: the PR (TT/FF) portion
    while ((token = read_lit(f)) != 0) {
      int lit = FROM_DIMACS_LIT(token);
      insert_witness_lit(lit, line_num);
      if (lit == pivot) break;
      FATAL_ERR_IF(lit == NEGATE_LIT(pivot), "[line " SRID_FMT "] "
        "In the PR part of the witness, the pivot %d maps to FF",
        TO_DIMACS_LINE(line_num), TO_DIMACS_LIT(pivot));
    }

    if (token == 0) goto cap_off_the_witness; // Skip over the SR portion

    // Second phase: the SR (l -> m) portion
    while ((token = read_lit(f)) != 0) {
      int lit = FROM_DIMACS_LIT(token);
      // TODO: throw an error if the literal is negated (and not the pivot)

      // Read the mapped literal
      token = read_lit(f);
      FATAL_ERR_IF(token == 0, "[line " SRID_FMT "] "
        "In the SR part of the witness, the mapping is missing for %d",
        TO_DIMACS_LINE(line_num), TO_DIMACS_LIT(lit));
      int mapped_lit = FROM_DIMACS_LIT(token);

      // Design choice: throw an error if the literals match.
      // This helps ensure that witnesses are properly formed and minimal.
      // Special case: the pivot is allowed to map to itself.
      FATAL_ERR_IF(lit == mapped_lit && VAR_FROM_LIT(lit) != VAR_FROM_LIT(pivot),
        "[line " SRID_FMT "] Witness maps literal %d to itself",
        TO_DIMACS_LINE(line_num), TO_DIMACS_LIT(lit));

      insert_witness_lit(lit, line_num);
      insert_witness_lit(mapped_lit, line_num);
    }

    cap_off_the_witness:
    // Because the witness might get minimized later, explicitly mark the end.
    ra_insert_int_elt(&witnesses, WITNESS_TERM);
  }

  // Put the SR clause in "standard form" and check for tautology
  int is_taut = sort_and_dedup_new_sr_clause();
  FATAL_ERR_IF(is_taut, "[line " SRID_FMT "] The SR clause is a tautology.",
    TO_DIMACS_LINE(line_num));

  commit_and_return:
  // Officially add both the SR clause and its witness to the data structures
  commit_clause();
  ra_commit_range(&witnesses);
}
