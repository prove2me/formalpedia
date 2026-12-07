-- Prove2me | solution 2 for ManyPts.count_p5_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:13.130018+00:00
-- url     : https://prove2.me/submissions/9f07dc55-9e9f-4e93-a24c-d4bd17dd3060

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [1,0,4,0,0,0,1] 5 = 12 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
