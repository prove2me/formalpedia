-- Prove2me | solution 4 for ManyPts.smooth_p5_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:20.261479+00:00
-- url     : https://prove2.me/submissions/8b4b101c-f48b-4ccb-a110-3864cc357b99

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : bezoutOK [0,3,0,1] [0,2] [2,0,1] 5 = true := by
  first | rfl | decide
