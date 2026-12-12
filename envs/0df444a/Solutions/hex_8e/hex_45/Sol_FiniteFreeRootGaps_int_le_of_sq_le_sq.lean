-- Prove2me | solution 1 for FiniteFreeRootGaps.int_le_of_sq_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:13:44.638042+00:00
-- url     : https://prove2.me/submissions/6f1d552e-8b18-44ee-91ad-2b256b72e931

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsq : x * x ≤ y * y) : x ≤ y := by
  by_cases h : x ≤ y
  · exact h
  · have hpos1 : 0 < x - y := by omega
    have hpos2 : 0 < x + y := by omega
    have hprod : 0 < (x - y) * (x + y) := Int.mul_pos hpos1 hpos2
    have hid : (x - y) * (x + y) = x * x - y * y := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
      omega
    rw [hid] at hprod
    omega
