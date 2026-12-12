-- Prove2me | solution 1 for CliffordSchurWeyl.thm26_all_d_T1_eigenvalue_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:33:52.925017+00:00
-- url     : https://prove2.me/submissions/d76becac-442c-4ff4-86d5-20e1ebab4a5b

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_56.hex_67.Thm_CliffordSchurWeyl_sq_nonneg

open CliffordSchurWeyl

theorem solution (d : Int) (hd : 8 ≤ d) :
    0 < 12 * (d * d * d) - 76 * (d * d) + 120 * d - 32 := by
  have h1 : 12 * (d * d * d) - 76 * (d * d) + 120 * d - 32 =
            (d - 8) * (12 * (d * d) + 20 * d + 280) + 2208 := by
    simp only [Int.sub_mul, Int.mul_add]
    have c1 : d * (12 * (d * d)) = 12 * (d * d * d) := by ac_rfl
    have c2 : d * (20 * d) = 20 * (d * d) := by ac_rfl
    rw [c1, c2]; omega
  rw [h1]
  have hp1 : 0 ≤ d - 8 := by omega
  have hp2 : 0 ≤ 12 * (d * d) + 20 * d + 280 := by
    have hdd := sq_nonneg d
    omega
  have hprod := Int.mul_nonneg hp1 hp2
  omega
