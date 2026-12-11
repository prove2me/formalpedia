-- Prove2me | solution 2 for CoadjointFlagSync.abel_summation_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:48:51.240106+00:00
-- url     : https://prove2.me/submissions/15288d1b-0121-4b3b-a60e-fdb2dd85575d

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (l1 l2 l3 l4 x12 x13 x14 x23 x24 x34 : Int) :
    (l1 - l2) * x12 + (l1 - l3) * x13 + (l1 - l4) * x14
      + (l2 - l3) * x23 + (l2 - l4) * x24 + (l3 - l4) * x34
      = (l1 - l2) * (x12 + x13 + x14)
        + (l2 - l3) * (x13 + x14 + x23 + x24)
        + (l3 - l4) * (x14 + x24 + x34) := by
  have h13 : l1 - l3 = (l1 - l2) + (l2 - l3) := by omega
  have h14 : l1 - l4 = (l1 - l2) + (l2 - l3) + (l3 - l4) := by omega
  have h24 : l2 - l4 = (l2 - l3) + (l3 - l4) := by omega
  rw [h13, h14, h24]
  simp only [Int.add_mul, Int.mul_add]
  omega
