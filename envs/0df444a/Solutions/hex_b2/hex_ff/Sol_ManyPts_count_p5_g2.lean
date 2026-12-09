-- Prove2me | solution 1 for ManyPts.count_p5_g2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:05.575485+00:00
-- url     : https://prove2.me/submissions/609401e0-f33b-4f34-b2ba-693f69c989da

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : npoints [1,0,4,0,0,0,1] 5 = 12 := by decide
