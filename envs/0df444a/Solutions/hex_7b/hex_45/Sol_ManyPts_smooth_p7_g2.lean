-- Prove2me | solution 1 for ManyPts.smooth_p7_g2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:18.404785+00:00
-- url     : https://prove2.me/submissions/6c5488e2-6c1b-4b6c-9371-72c00c542f0e

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : bezoutOK [1,0,0,0,0,0,1] [1] [0,1] 7 = true := by decide
