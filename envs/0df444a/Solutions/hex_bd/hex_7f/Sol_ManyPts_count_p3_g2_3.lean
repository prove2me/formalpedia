-- Prove2me | solution 3 for ManyPts.count_p3_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:43.300477+00:00
-- url     : https://prove2.me/submissions/41f9d6bc-0205-42fc-b2bd-a3dd68138b45

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [1,0,2,0,0,0,1] 3 = 8 := by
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
  | (try unfold npoints; first | rfl | ring | abel | norm_num | simp_all | grind)
