-- Prove2me | solution 3 for ThreeSum.LightBooleanDot.dot_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:46:18.344144+00:00
-- url     : https://prove2.me/submissions/768d71bb-4f26-4a64-b2d5-4934467e0324

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_0d.hex_71.Def_Submission_ThreeSum_LightBooleanDot
set_option autoImplicit false
open ThreeSum ThreeSum.LightBooleanDot
open Light Finset
open scoped BigOperators
theorem solution (f g : ℕ → ℕ) : dot f g 0 = 0 := by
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
  | (try unfold dot; first | rfl | simp_all | ring | omega | grind | aesop)
