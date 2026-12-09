-- Prove2me | solution 1 for ManyPts.smooth_p5_g1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:03.176866+00:00
-- url     : https://prove2.me/submissions/8acf2efd-9728-46cf-a010-cb42745c5915

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : bezoutOK [0,3,0,1] [0,2] [2,0,1] 5 = true := by decide
