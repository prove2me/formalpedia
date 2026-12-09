-- Prove2me | solution 1 for ManyPts.count_p3_g2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:46:55.350269+00:00
-- url     : https://prove2.me/submissions/ae960dab-5404-4fe8-b8d1-a0ba75872822

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : npoints [1,0,2,0,0,0,1] 3 = 8 := by decide
