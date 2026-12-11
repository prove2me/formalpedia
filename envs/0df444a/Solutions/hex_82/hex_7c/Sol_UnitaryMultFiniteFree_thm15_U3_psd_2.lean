-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm15_U3_psd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:17:27.946608+00:00
-- url     : https://prove2.me/submissions/a7eea6ae-5c96-4578-8be9-597b6faa0f80

import Theorems.hex_a7.hex_19.Thm_UnitaryMultFiniteFree_int_sum_three_sq_nonneg

open UnitaryMultFiniteFree

theorem solution (x y : Int) :
    0 ≤ 2 * (x * x) - 2 * (x * y) + 2 * (y * y) := by
  have h : 2 * (x * x) - 2 * (x * y) + 2 * (y * y) = x * x + y * y + (x - y) * (x - y) := by
    have hsq : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
      omega
    rw [hsq]
    omega
  rw [h]
  exact int_sum_three_sq_nonneg x y (x - y)
