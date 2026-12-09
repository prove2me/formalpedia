-- Prove2me | solution 1 for ManyPts.count_p11_g2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:26.130473+00:00
-- url     : https://prove2.me/submissions/ea8c67cd-e7c1-4df9-b181-b86885675313

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : npoints [9,0,8,0,2,0,1] 11 = 24 := by decide
