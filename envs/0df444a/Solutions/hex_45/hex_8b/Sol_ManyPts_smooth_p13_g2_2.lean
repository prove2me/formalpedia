-- Prove2me | solution 2 for ManyPts.smooth_p13_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:43.246376+00:00
-- url     : https://prove2.me/submissions/cf786102-4d71-4507-95c6-c9f0c8b21925

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [0,9,0,4,0,1] [0,6,0,8] [3,0,3,0,1] 13 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
