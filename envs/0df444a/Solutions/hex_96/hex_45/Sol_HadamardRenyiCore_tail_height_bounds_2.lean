-- Prove2me | solution 2 for HadamardRenyiCore.tail_height_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T18:06:58.451389+00:00
-- url     : https://prove2.me/submissions/bbdd7cb0-bb63-4e34-9e18-11d6fd3ded30

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore
theorem solution (s x y D : Int) (hs : 0 < s) (hx : 0 ≤ x)
    (hy0 : 0 ≤ y) (hyD : y ≤ D) :
    0 ≤ (D - y) * (s * x + D) ∧ 0 ≤ D * D - y * y := by
  have hD : 0 ≤ D := Int.le_trans hy0 hyD
  have h1 : 0 ≤ D - y := Int.sub_nonneg.mpr hyD
  have h2 : 0 ≤ s * x + D := Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt hs) hx) hD
  have h3 : 0 ≤ D + y := Int.add_nonneg hD hy0
  constructor
  · exact Int.mul_nonneg h1 h2
  · have := Int.mul_nonneg h1 h3
    have e : (D - y) * (D + y) = D * D - y * y := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      rw [Int.mul_comm y D]; omega
    omega
