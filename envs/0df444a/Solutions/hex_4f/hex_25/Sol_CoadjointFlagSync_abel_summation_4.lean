-- Prove2me | solution 1 for CoadjointFlagSync.abel_summation_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:05:37.844153+00:00
-- url     : https://prove2.me/submissions/d86c8f7d-bd18-42f4-a12f-7d76601e7c1b

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (l1 l2 l3 l4 x12 x13 x14 x23 x24 x34 : Int) :
    (l1 - l2) * x12 + (l1 - l3) * x13 + (l1 - l4) * x14
      + (l2 - l3) * x23 + (l2 - l4) * x24 + (l3 - l4) * x34
      = (l1 - l2) * (x12 + x13 + x14)
        + (l2 - l3) * (x13 + x14 + x23 + x24)
        + (l3 - l4) * (x14 + x24 + x34) := by ring
