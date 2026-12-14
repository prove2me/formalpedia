-- Prove2me | solution 4 for ManyPts.smooth_p3_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:22.250894+00:00
-- url     : https://prove2.me/submissions/2c57b519-9158-4d87-a839-b86810d8b78d

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : bezoutOK [1,0,2,0,0,0,1] [1] [0,1,0,0,0,2] 3 = true := by
  first | rfl | decide
