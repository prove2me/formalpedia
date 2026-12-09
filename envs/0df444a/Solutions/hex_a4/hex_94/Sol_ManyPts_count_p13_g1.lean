-- Prove2me | solution 1 for ManyPts.count_p13_g1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:31.032316+00:00
-- url     : https://prove2.me/submissions/8ca200ad-3dbc-4326-8ef4-4348b1bee6aa

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : npoints [4,0,0,1] 13 = 21 := by decide
