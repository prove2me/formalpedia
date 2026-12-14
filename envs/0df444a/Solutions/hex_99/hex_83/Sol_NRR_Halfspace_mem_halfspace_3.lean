-- Prove2me | solution 3 for NRR.Halfspace.mem_halfspace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:33.492567+00:00
-- url     : https://prove2.me/submissions/4095b0e3-ba62-43d0-98ff-690a750893b6

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace
theorem solution (u x : E2) (c : ℝ) :
    x ∈ Halfspace.of u c ↔ ⟪u, x⟫ ≤ c := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Halfspace.of; first | tauto | simp_all | grind | aesop)
