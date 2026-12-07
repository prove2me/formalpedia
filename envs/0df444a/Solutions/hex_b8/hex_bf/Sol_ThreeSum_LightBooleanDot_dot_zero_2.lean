-- Prove2me | solution 2 for ThreeSum.LightBooleanDot.dot_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:34.886462+00:00
-- url     : https://prove2.me/submissions/067ff6a7-7095-4898-96db-898c6c914dd8

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_0d.hex_71.Def_Submission_ThreeSum_LightBooleanDot
set_option autoImplicit false
open ThreeSum ThreeSum.LightBooleanDot
open Light Finset
open scoped BigOperators
theorem solution (f g : ℕ → ℕ) : dot f g 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
