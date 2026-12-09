-- Prove2me | solution 1 for ManyPts.smooth_p13_g2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:38.477739+00:00
-- url     : https://prove2.me/submissions/062d2fbd-8ecc-4e5e-b615-437cce8528f8

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : bezoutOK [0,9,0,4,0,1] [0,6,0,8] [3,0,3,0,1] 13 = true := by decide
