-- Prove2me | solution 2 for CoadjointFlagSync.two_sq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:06:59.922473+00:00
-- url     : https://prove2.me/submissions/b21c9d72-f6e6-46c0-a9e9-07f4b5b415c4

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (a b : Int) :
    2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by ring
