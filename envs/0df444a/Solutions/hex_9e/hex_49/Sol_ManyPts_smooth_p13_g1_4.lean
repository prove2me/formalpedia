-- Prove2me | solution 4 for ManyPts.smooth_p13_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:20.31454+00:00
-- url     : https://prove2.me/submissions/d6fba90e-ece8-4353-a2b0-d708eda8fe38

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : bezoutOK [4,0,0,1] [10] [0,1] 13 = true := by
  first | rfl | decide
