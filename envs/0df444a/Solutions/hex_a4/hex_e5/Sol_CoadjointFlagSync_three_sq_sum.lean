-- Prove2me | solution 1 for CoadjointFlagSync.three_sq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:06:43.730378+00:00
-- url     : https://prove2.me/submissions/2664c693-b50e-4fb0-b42d-7a91bdb0b480

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (a b c : Int) :
    3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c)
      = (a - b) * (a - b) + (a - c) * (a - c) + (b - c) * (b - c) := by ring
