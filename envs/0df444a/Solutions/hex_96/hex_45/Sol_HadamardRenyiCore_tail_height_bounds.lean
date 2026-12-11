-- Prove2me | solution 1 for HadamardRenyiCore.tail_height_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T18:00:42.020668+00:00
-- url     : https://prove2.me/submissions/6689827e-0b66-4e97-a101-76f57eb03837

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore
theorem solution (s x y D : Int) (hs : 0 < s) (hx : 0 ≤ x)
    (hy0 : 0 ≤ y) (hyD : y ≤ D) :
    0 ≤ (D - y) * (s * x + D) ∧ 0 ≤ D * D - y * y := by
  have hD : 0 ≤ D := Int.le_trans hy0 hyD
  have h1 : 0 ≤ D - y := Int.sub_nonneg_of_le hyD
  constructor
  · exact Int.mul_nonneg h1 (Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt hs) hx) hD)
  · have h2 : D * D - y * y = (D - y) * (D + y) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm y D]; omega
    rw [h2]
    exact Int.mul_nonneg h1 (Int.add_nonneg hD hy0)
