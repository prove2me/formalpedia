-- Prove2me | solution 3 for ManyPts.count_p7_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:42.953848+00:00
-- url     : https://prove2.me/submissions/9dd4b8b4-7aaf-4311-b033-cd35e4b8edd1

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [3,0,0,1] 7 = 13 := by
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
