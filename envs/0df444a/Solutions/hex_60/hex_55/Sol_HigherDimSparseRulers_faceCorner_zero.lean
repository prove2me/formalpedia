-- Prove2me | solution 1 for HigherDimSparseRulers.faceCorner_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:39:18.927865+00:00
-- url     : https://prove2.me/submissions/a1b60dae-f54e-4b06-bd42-16dc809928a5

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (q : Int) (t : Nat → Int) : faceCorner q t 0 = 0 := by
  simp [faceCorner]
