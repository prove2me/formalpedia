-- Prove2me | solution 2 for ManyPts.smooth_p5_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:41.924298+00:00
-- url     : https://prove2.me/submissions/8c315f76-3bb3-46fb-a2ef-19fe023b32d2

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [0,3,0,1] [0,2] [2,0,1] 5 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
