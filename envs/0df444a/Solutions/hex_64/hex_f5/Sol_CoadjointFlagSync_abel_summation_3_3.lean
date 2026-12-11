-- Prove2me | solution 3 for CoadjointFlagSync.abel_summation_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:48:34.561578+00:00
-- url     : https://prove2.me/submissions/024946f8-e1c1-4529-81cc-61b1d85a4100

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (l1 l2 l3 x12 x13 x23 : Int) :
    (l1 - l2) * x12 + (l1 - l3) * x13 + (l2 - l3) * x23
      = (l1 - l2) * (x12 + x13) + (l2 - l3) * (x13 + x23) := by
  have h : l1 - l3 = (l1 - l2) + (l2 - l3) := by omega
  rw [h, Int.add_mul, Int.mul_add, Int.mul_add]
  omega
