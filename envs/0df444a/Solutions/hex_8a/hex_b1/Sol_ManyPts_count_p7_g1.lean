-- Prove2me | solution 1 for ManyPts.count_p7_g1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:10.470049+00:00
-- url     : https://prove2.me/submissions/3c460577-993c-45dd-a162-d2a1103b8c43

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : npoints [3,0,0,1] 7 = 13 := by decide
