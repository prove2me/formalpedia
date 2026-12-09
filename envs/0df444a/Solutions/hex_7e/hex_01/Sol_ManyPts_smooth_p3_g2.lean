-- Prove2me | solution 1 for ManyPts.smooth_p3_g2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:46:58.140847+00:00
-- url     : https://prove2.me/submissions/61b84d53-df0b-4be8-ad84-dfa9c00150f8

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : bezoutOK [1,0,2,0,0,0,1] [1] [0,1,0,0,0,2] 3 = true := by decide
