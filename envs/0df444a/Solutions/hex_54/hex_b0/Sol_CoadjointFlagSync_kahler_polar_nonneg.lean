-- Prove2me | solution 1 for CoadjointFlagSync.kahler_polar_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:26:06.086141+00:00
-- url     : https://prove2.me/submissions/cde76269-774c-4873-bf56-955182817a88

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (ap1 am1 ap2 am2 : Int)
    (h1 : 0 ≤ ap1) (h2 : 0 ≤ am1) (h3 : 0 ≤ ap2) (h4 : 0 ≤ am2) :
    0 ≤ 4 * (ap1 * am2 + am1 * ap2) := by
  positivity
