-- Prove2me | solution 2 for re_inner_le_norm_mul_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:17:18.345509+00:00
-- url     : https://prove2.me/submissions/939c6eed-8e7c-43c6-85c6-322ec4693534

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (A : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪x, A x⟫_ℂ ≤ ‖A‖ * ‖x‖ ^ 2 :=
  calc RCLike.re ⟪x, A x⟫_ℂ ≤ ‖⟪x, A x⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring
