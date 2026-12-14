-- Prove2me | solution 2 for NRR.Halfspace.of_eq_lowerClosedHalfspace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:39.429403+00:00
-- url     : https://prove2.me/submissions/cc0f74d4-25a4-4b85-87e6-d352117f4be1

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace
theorem solution (u : E2) (c : ℝ) :
    Halfspace.of u c = Geometry.lowerClosedHalfspace u c := by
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
  | (try unfold Halfspace.of; try unfold Geometry.lowerClosedHalfspace; first | rfl | ring | abel | norm_num | simp_all | grind)
