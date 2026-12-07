-- Prove2me | solution 2 for ManyPts.herm_F49
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:18.13405+00:00
-- url     : https://prove2.me/submissions/7df4d314-5b38-4ff2-8842-78b0be4b7bcb

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : projPoints 7 0 1 8 = 344 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
