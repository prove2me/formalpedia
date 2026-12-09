-- Prove2me | solution 1 for ManyPts.count_p3_g1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:46:50.271208+00:00
-- url     : https://prove2.me/submissions/614885b7-a4ad-48c2-84ee-91db14e7eb55

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : npoints [1,2,0,1] 3 = 7 := by decide
