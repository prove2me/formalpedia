-- Prove2me | solution 2 for ManyPts.smooth_p11_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:07.044663+00:00
-- url     : https://prove2.me/submissions/53d4df70-fd01-498c-bc23-a7f2c5f435cb

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [3,1,0,1] [3,3] [3,10,10] 11 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
