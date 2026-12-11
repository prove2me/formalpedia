-- Prove2me | solution 4 for CoadjointFlagSync.three_sq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:25:00.193754+00:00
-- url     : https://prove2.me/submissions/d8b16285-62ff-4f3f-95eb-321ca3b9b578

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (a b c : Int) :
    3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c)
      = (a - b) * (a - b) + (a - c) * (a - c) + (b - c) * (b - c) := by
  ring
