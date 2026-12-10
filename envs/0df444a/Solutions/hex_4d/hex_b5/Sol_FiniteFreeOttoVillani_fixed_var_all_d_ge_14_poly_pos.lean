-- Prove2me | solution 1 for FiniteFreeOttoVillani.fixed_var_all_d_ge_14_poly_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:04:00.694985+00:00
-- url     : https://prove2.me/submissions/3bc354bd-5e18-46e7-8ffb-7bc3d6b625c7

import Theorems.hex_50.hex_2d.Thm_FiniteFreeOttoVillani_sq_nonneg

open FiniteFreeOttoVillani

theorem solution (d : Int) (hd : 14 ≤ d) :
    0 < 161 * (d * d) - 1887 * d - 3494 := by
  have hsq : 0 ≤ (d - 14) * (d - 14) := sq_nonneg (d - 14)
  have hid : 161 * (d * d) - 1887 * d - 3494
      = 161 * ((d - 14) * (d - 14)) + 2621 * (d - 14) + 1644 := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  omega
