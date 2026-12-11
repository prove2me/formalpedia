-- Prove2me | solution 2 for RechtReComplete45.even_degree_barrier_sign_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:30:45.80743+00:00
-- url     : https://prove2.me/submissions/33c3bf36-297c-4440-ab06-a9c9f455f2fe

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
import Theorems.hex_73.hex_e0.Thm_RechtReComplete45_fact_pos

open RechtReComplete45

theorem solution (d : Nat) :
    ¬ (fact (2 * d) ≥ 0 ∧ -fact (2 * d) ≥ 0) := by
  have hp := fact_pos (2 * d)
  omega
