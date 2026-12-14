-- Prove2me | solution 4 for ManyPts.smooth_p7_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:21.978055+00:00
-- url     : https://prove2.me/submissions/0752879b-550e-4cf0-9c63-14a04e231e1c

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : bezoutOK [1,0,0,0,0,0,1] [1] [0,1] 7 = true := by
  first | rfl | decide
