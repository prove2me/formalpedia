-- Prove2me | solution 2 for ManyPts.count_p11_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:16.346558+00:00
-- url     : https://prove2.me/submissions/9cfb5ceb-a088-41d7-917e-b1ed2edea729

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [9,0,8,0,2,0,1] 11 = 24 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
