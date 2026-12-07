-- Prove2me | solution 2 for ManyPts.smooth_p13_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:33.750022+00:00
-- url     : https://prove2.me/submissions/54ff4bf1-312d-4842-859e-147d7ec14143

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [4,0,0,1] [10] [0,1] 13 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
