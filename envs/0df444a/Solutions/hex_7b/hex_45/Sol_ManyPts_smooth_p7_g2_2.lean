-- Prove2me | solution 2 for ManyPts.smooth_p7_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:56.527059+00:00
-- url     : https://prove2.me/submissions/50421661-0efb-403e-814d-afcefa47b27d

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [1,0,0,0,0,0,1] [1] [0,1] 7 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
