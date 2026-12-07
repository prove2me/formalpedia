-- Prove2me | solution 2 for ManyPts.count_p13_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:51.465015+00:00
-- url     : https://prove2.me/submissions/457ba8b5-4b59-4a7b-bbe4-c315d95b2141

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [4,0,0,1] 13 = 21 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
