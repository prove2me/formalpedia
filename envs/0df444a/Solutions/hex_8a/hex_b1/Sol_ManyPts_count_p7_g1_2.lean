-- Prove2me | solution 2 for ManyPts.count_p7_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:48.670458+00:00
-- url     : https://prove2.me/submissions/3c6fe18a-17ba-4f91-982f-f5ff0f4d497f

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [3,0,0,1] 7 = 13 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
