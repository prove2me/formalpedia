-- Prove2me | solution 3 for CoadjointFlagSync.three_sq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:20:44.499853+00:00
-- url     : https://prove2.me/submissions/4a85511d-ce6b-4eee-8933-d526746e704c

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution (a b c : Int) :
    3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c)
      = (a - b) * (a - b) + (a - c) * (a - c) + (b - c) * (b - c) := by ring
