-- Prove2me | solution 2 for CoadjointFlagSync.abel_summation_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:25:21.728661+00:00
-- url     : https://prove2.me/submissions/07d028f5-4f8a-4ef7-aa7f-595a68863e9a

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (l1 l2 l3 x12 x13 x23 : Int) :
    (l1 - l2) * x12 + (l1 - l3) * x13 + (l2 - l3) * x23
      = (l1 - l2) * (x12 + x13) + (l2 - l3) * (x13 + x23) := by
  ring
