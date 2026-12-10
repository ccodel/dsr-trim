/**
 * @file sr_parser.c
 * @brief Parser for SR certificate and LSR proof files.
 * 
 * @author Cayden Codel (ccodel@andrew.cmu.edu)
 * @date 2024-02-19
 */

#include <stdlib.h>
#include <stdio.h>
#include <limits.h>

#include "global_data.h"
#include "global_parsing.h"
#include "range_array.h"
#include "xmalloc.h"
#include "sr_parser.h"
#include "logger.h"

////////////////////////////////////////////////////////////////////////////////

void parse_sr_clause_and_witness(FILE *f, srid_t line_num) {
  if (p_strategy == PS_EAGER) {
    ra_commit_empty_ranges_until(&witnesses, line_num);
  } else {
    ra_reset(&witnesses);
  }

  new_clause_size = 0;
  int res, num_times_found_pivot = 0;
  int token, pivot, prev_lit, lit = -1;
  int subst_pair_incomplete = 0;
  uint num_witness_atoms_parsed = 0;

  // Read the SR clause and witness until a 0 is read
  while ((token = read_lit(f)) != 0) {
    prev_lit = lit;
    lit = FROM_DIMACS_LIT(token);

    if (num_times_found_pivot == 0) {
      pivot = lit; // First lit in a nonempty clause is the pivot
      num_times_found_pivot++;
    } else if (lit == pivot) {
      num_times_found_pivot++;
      if (num_times_found_pivot == 3) {
        // The occurrence of the pivot acts as a separator
        // Add it to the witness, but account for a now incomplete "pair"
        subst_pair_incomplete = !subst_pair_incomplete;
        prev_lit = -1;
      }
    }

    switch (num_times_found_pivot) {
      case 1: // We're reading the clause
        insert_lit(lit);
        break;
      default: // We're reading the substitution part of the witness
        // Only the pivot is allowed to map to itself
        FATAL_ERR_IF(subst_pair_incomplete && prev_lit == lit
          && VAR_FROM_LIT(lit) != VAR_FROM_LIT(pivot),
          "[line " SRID_FMT "] Witness maps literal %d to itself",
          TO_DIMACS_LINE(line_num), TO_DIMACS_LIT(lit));
        subst_pair_incomplete = !subst_pair_incomplete;
      case 2:  // We're reading the witness (waterfalls from above)
        FATAL_ERR_IF(VAR_FROM_LIT(lit) > max_var,
          "[line " SRID_FMT "] Var %d out of range.",
          TO_DIMACS_LINE(line_num), VAR_FROM_LIT(lit));
        FATAL_ERR_IF(num_times_found_pivot == 2 && lit == NEGATE_LIT(pivot),
          "[line " SRID_FMT "] "
          "In the PR part of the witness, the pivot %d maps to FF",
          TO_DIMACS_LINE(line_num), TO_DIMACS_LIT(pivot));
        num_witness_atoms_parsed++;
        ra_insert_int_elt(&witnesses, lit);
        break;
    }
  }

  FATAL_ERR_IF(subst_pair_incomplete,
    "[line " SRID_FMT "] Missing half of subst map.", TO_DIMACS_LINE(line_num));

  // Because the witness might get minimized, we add the witness terminator
  if (num_witness_atoms_parsed > 0) {
    ra_insert_int_elt(&witnesses, WITNESS_TERM);
  } else if (num_times_found_pivot > 0) {
    /*
      Since `num_witness_atoms_parsed == 0`, meaning the witness is empty,
      we know that the clause cannot be empty and must be UP or DRAT.
      In the case of DRAT, we need to store the pivot, since the literals
      might get re-ordered by the watch pointers during backwards checking
      in dsr-trim.
    */
    ra_insert_int_elt(&witnesses, pivot);
  }

  // Put the SR clause in "standard form" and check for tautology
  int is_taut = sort_and_dedup_new_sr_clause();
  FATAL_ERR_IF(is_taut, "[line " SRID_FMT "] The SR clause is a tautology.",
    TO_DIMACS_LINE(line_num));

  // Officially add both the SR clause and its witness to the data structures
  commit_clause();
  ra_commit_range(&witnesses);
}
