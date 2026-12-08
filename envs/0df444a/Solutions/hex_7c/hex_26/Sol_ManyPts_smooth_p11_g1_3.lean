-- Prove2me | solution 3 for ManyPts.smooth_p11_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:43:47.541825+00:00
-- url     : https://prove2.me/submissions/53079613-86a3-4544-8806-3dc490410773

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [3,1,0,1] [3,3] [3,10,10] 11 = true := by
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
