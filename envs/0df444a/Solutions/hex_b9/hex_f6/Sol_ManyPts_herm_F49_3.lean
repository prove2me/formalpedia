-- Prove2me | solution 3 for ManyPts.herm_F49
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:43.14354+00:00
-- url     : https://prove2.me/submissions/c9cb9ba4-dfd8-44b2-9b1e-b2f98ffc8e16

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : projPoints 7 0 1 8 = 344 := by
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
