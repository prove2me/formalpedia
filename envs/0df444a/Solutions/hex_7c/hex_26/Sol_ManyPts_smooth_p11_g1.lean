-- Prove2me | solution 1 for ManyPts.smooth_p11_g1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:23.672095+00:00
-- url     : https://prove2.me/submissions/d7122331-4b5d-4aa7-81cc-f86fb1c444a6

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : bezoutOK [3,1,0,1] [3,3] [3,10,10] 11 = true := by decide
