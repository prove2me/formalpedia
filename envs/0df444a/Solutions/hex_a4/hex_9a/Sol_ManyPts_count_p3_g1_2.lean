-- Prove2me | solution 2 for ManyPts.count_p3_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:43.493213+00:00
-- url     : https://prove2.me/submissions/767f6d79-f9dd-485b-aa8d-540d5a246634

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [1,2,0,1] 3 = 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
