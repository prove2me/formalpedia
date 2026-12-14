-- Prove2me | solution 4 for ManyPts.smooth_p13_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:22.614471+00:00
-- url     : https://prove2.me/submissions/bda1bef7-9f87-450e-9de9-863b0b29e2d0

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : bezoutOK [0,9,0,4,0,1] [0,6,0,8] [3,0,3,0,1] 13 = true := by
  first | rfl | decide
