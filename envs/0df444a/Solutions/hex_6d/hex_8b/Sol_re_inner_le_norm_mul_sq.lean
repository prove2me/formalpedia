-- Prove2me | solution 1 for re_inner_le_norm_mul_sq
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:57:36.496182+00:00
-- url     : https://prove2.me/submissions/0b5223d7-9ddc-48ec-a3fc-bea9fd296081

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem solution (A : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪x, A x⟫_ℂ ≤ ‖A‖ * ‖x‖ ^ 2 := by
  calc RCLike.re ⟪x, A x⟫_ℂ ≤ ‖⟪x, A x⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring
