-- Prove2me | solution 4 for ManyPts.smooth_p11_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:22.017881+00:00
-- url     : https://prove2.me/submissions/a2e2b707-e54f-4c8e-852a-e8ed1f0c41c5

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : bezoutOK [3,1,0,1] [3,3] [3,10,10] 11 = true := by
  first | rfl | decide
