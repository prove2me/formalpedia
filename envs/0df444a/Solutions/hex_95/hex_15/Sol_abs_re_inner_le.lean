-- Prove2me | solution 1 for abs_re_inner_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:34:01.312425+00:00
-- url     : https://prove2.me/submissions/69fa789a-1535-4c3e-ba44-297c85a76da0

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

theorem solution (D : F →L[ℂ] F) (a b : F) :
    |RCLike.re ⟪a, D b⟫_ℂ| ≤ ‖D‖ * ‖a‖ * ‖b‖ := by
  calc |RCLike.re ⟪a, D b⟫_ℂ| ≤ ‖⟪a, D b⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖a‖ * ‖D b‖ := norm_inner_le_norm _ _
    _ ≤ ‖a‖ * (‖D‖ * ‖b‖) := by gcongr; exact D.le_opNorm b
    _ = ‖D‖ * ‖a‖ * ‖b‖ := by ring
