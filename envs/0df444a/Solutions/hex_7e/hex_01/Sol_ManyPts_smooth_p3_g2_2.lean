-- Prove2me | solution 2 for ManyPts.smooth_p3_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:16.209091+00:00
-- url     : https://prove2.me/submissions/1be85284-0c17-4196-9ba9-8b0c8645c4c0

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [1,0,2,0,0,0,1] [1] [0,1,0,0,0,2] 3 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
