-- Prove2me | solution 2 for ManyPts.herm_F4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:11.381723+00:00
-- url     : https://prove2.me/submissions/9f78afea-e371-404c-8579-d06aa19f8725

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution  : projPoints 2 1 1 3 = 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
