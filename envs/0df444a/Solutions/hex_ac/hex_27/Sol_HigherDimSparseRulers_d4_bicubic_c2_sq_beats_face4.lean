-- Prove2me | solution 1 for HigherDimSparseRulers.d4_bicubic_c2_sq_beats_face4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:44:24.677734+00:00
-- url     : https://prove2.me/submissions/afce1712-19ab-4ce3-a3b1-eef4197f09d4

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution :
    (2352355 : Nat) ^ 4 < 32 * (1000000 : Nat) ^ 4 := by
  decide
