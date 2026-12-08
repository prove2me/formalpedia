-- Prove2me | solution 3 for ManyPts.herm_F4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:43.362288+00:00
-- url     : https://prove2.me/submissions/0f4df464-ec14-476d-bb4d-8c2b36b6260e

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution  : projPoints 2 1 1 3 = 9 := by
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
  | (try unfold projPoints; first | rfl | ring | abel | norm_num | simp_all | grind)
