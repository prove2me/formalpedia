-- Prove2me | solution 3 for ManyPts.smooth_p3_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:01:25.400222+00:00
-- url     : https://prove2.me/submissions/e26e4f4c-d10f-4687-aa49-8936acbf0cef

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [1,0,2,0,0,0,1] [1] [0,1,0,0,0,2] 3 = true := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold bezoutOK; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
