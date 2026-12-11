-- Prove2me | solution 2 for HigherDimSparseRulers.d4_bicubic_c2_sq_beats_face4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:45:59.767667+00:00
-- url     : https://prove2.me/submissions/3251e9ce-32d4-4c5c-a1be-b64df166eff1

import Mathlib
import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution :
    (2352355 : Nat) ^ 4 < 32 * (1000000 : Nat) ^ 4 := by norm_num
