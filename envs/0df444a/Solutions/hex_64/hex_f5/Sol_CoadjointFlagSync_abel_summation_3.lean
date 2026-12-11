-- Prove2me | solution 1 for CoadjointFlagSync.abel_summation_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:05:54.023903+00:00
-- url     : https://prove2.me/submissions/b7898eaa-203c-42c5-bf27-d925a59f4bb3

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (l1 l2 l3 x12 x13 x23 : Int) :
    (l1 - l2) * x12 + (l1 - l3) * x13 + (l2 - l3) * x23
      = (l1 - l2) * (x12 + x13) + (l2 - l3) * (x13 + x23) := by ring
