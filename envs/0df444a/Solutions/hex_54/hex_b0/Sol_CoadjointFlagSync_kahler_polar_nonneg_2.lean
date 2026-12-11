-- Prove2me | solution 2 for CoadjointFlagSync.kahler_polar_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:51:18.114481+00:00
-- url     : https://prove2.me/submissions/34b81fd8-9a9c-4840-bf2e-5eba3e57e6e2

import Mathlib.Tactic
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution (ap1 am1 ap2 am2 : Int)
    (h1 : 0 ≤ ap1) (h2 : 0 ≤ am1) (h3 : 0 ≤ ap2) (h4 : 0 ≤ am2) :
    0 ≤ 4 * (ap1 * am2 + am1 * ap2) := by positivity
