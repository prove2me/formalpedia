-- Prove2me | solution 2 for FiniteFreeOttoVillani.fixed_var_all_d_ge_14_poly_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:04:23.502664+00:00
-- url     : https://prove2.me/submissions/db60bf78-c472-4acd-a1dc-aa41ac452bb1

import Mathlib.Tactic.Linarith
theorem solution (d : Int) (hd : 14 ≤ d) :
    0 < 161 * (d * d) - 1887 * d - 3494 := by
  nlinarith [mul_le_mul_of_nonneg_left hd (by omega : (0:Int) ≤ d - 14), hd]
