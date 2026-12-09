-- Prove2me | solution 1 for ManyPts.smooth_p13_g1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:33.587885+00:00
-- url     : https://prove2.me/submissions/59430736-d8eb-47e8-8263-76ca83095f7a

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : bezoutOK [4,0,0,1] [10] [0,1] 13 = true := by decide
