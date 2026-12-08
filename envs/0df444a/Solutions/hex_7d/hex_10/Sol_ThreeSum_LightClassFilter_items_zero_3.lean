-- Prove2me | solution 3 for ThreeSum.LightClassFilter.items_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:44:11.278259+00:00
-- url     : https://prove2.me/submissions/b745fb96-e8a7-4950-bd8f-21e91cbdffa7

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Definitions.hex_f4.hex_31.Def_Submission_ThreeSum_LightClassFilter
set_option autoImplicit false
open ThreeSum ThreeSum.LightClassFilter
open Light
set_option maxHeartbeats 1200000
theorem solution (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) :
    items x color want scale 0 = [] := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold items; try unfold color; try unfold want; first | rfl | simp_all | ring | omega | grind | aesop)
