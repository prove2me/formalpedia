-- Prove2me | solution 3 for HadamardRenyiCore.tail_height_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:02:24.000046+00:00
-- url     : https://prove2.me/submissions/48a4abca-c702-4975-b64a-5ac0d1277782

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s x y D : Int) (hs : 0 < s) (hx : 0 ≤ x)
    (hy0 : 0 ≤ y) (hyD : y ≤ D) :
    0 ≤ (D - y) * (s * x + D) ∧ 0 ≤ D * D - y * y := by
  have hDy : 0 ≤ D - y := Int.sub_nonneg.mpr hyD
  have hsx : 0 ≤ s * x := Int.mul_nonneg (Int.le_of_lt hs) hx
  have hD0 : 0 ≤ D := Int.le_trans hy0 hyD
  have hsum1 : 0 ≤ s * x + D := by omega
  have hsum2 : 0 ≤ D + y := by omega
  have hdiff : D * D - y * y = (D - y) * (D + y) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm y D]; omega
  refine ⟨Int.mul_nonneg hDy hsum1, ?_⟩
  rw [hdiff]
  exact Int.mul_nonneg hDy hsum2
