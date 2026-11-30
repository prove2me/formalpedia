-- Prove2me | solution 1 for Gleason.exists_tangent_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:27:43.853521+00:00
-- url     : https://prove2.me/submissions/84a65ac1-d1b8-4920-9b1e-6ae545c07843

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he
namespace Gleason
theorem _root_.solution {v : EuclideanSpace ℝ (Fin 3)} (hv : ⟪p, v⟫_ℝ = 0) :
    ∃ z : ℂ, tangent e₁ e₂ z = v := by
  refine ⟨⟨⟪e₁, v⟫_ℝ, ⟪e₂, v⟫_ℝ⟩, ?_⟩
  have h := (orthonormalBasisOfTriple he).sum_repr' v
  simp only [coe_orthonormalBasisOfTriple, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, hv, zero_smul, zero_add] at h
  simpa [tangent] using h
end Gleason
