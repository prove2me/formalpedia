-- Prove2me | solution 2 for abs_re_inner_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:45.512161+00:00
-- url     : https://prove2.me/submissions/5c3aa7b8-4860-41e9-bbc1-68b5ec2325e0

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
omit [FiniteDimensional ℂ F]
theorem _root_.solution (D : F →L[ℂ] F) (a b : F) :
    |RCLike.re ⟪a, D b⟫_ℂ| ≤ ‖D‖ * ‖a‖ * ‖b‖ := by
  calc |RCLike.re ⟪a, D b⟫_ℂ| ≤ ‖⟪a, D b⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖a‖ * ‖D b‖ := norm_inner_le_norm _ _
    _ ≤ ‖a‖ * (‖D‖ * ‖b‖) := by gcongr; exact D.le_opNorm b
    _ = ‖D‖ * ‖a‖ * ‖b‖ := by ring
