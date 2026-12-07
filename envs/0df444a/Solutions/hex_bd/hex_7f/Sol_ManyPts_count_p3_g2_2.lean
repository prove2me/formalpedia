-- Prove2me | solution 2 for ManyPts.count_p3_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:07.082578+00:00
-- url     : https://prove2.me/submissions/c699821d-7278-4d2e-a331-f90e8ede240a

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [1,0,2,0,0,0,1] 3 = 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
