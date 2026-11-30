-- Prove2me | solution 1 for Gleason.ProjectionPackage.isRealPlaneRegular_of_triples
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:15:04.642686+00:00
-- url     : https://prove2.me/submissions/cc3de2ff-71f1-4fa9-ac13-f72b845b3776

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
public import Theorems.hex_2d.hex_fa.Thm_Gleason_ProjectionPackage_exists_orthonormal_triple
public import Theorems.hex_bc.hex_36.Thm_Gleason_ProjectionPackage_realCombination_two
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo
attribute [local simp] Gleason.ProjectionPackage.ext_zero

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution (hN : 3 ≤ N)
    (h : ∀ e : Fin 3 → EuclideanSpace ℂ (Fin N), Orthonormal ℂ e →
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → OP.realRestrict e x = ⇑x ⬝ᵥ (A *ᵥ ⇑x)) :
    IsRealPlaneRegular OP.frame := by
  intro x y hxy α β hαβ
  obtain ⟨z, hxyz⟩ := exists_orthonormal_triple hN hxy
  obtain ⟨A, hA, hAf⟩ := h ![x, y, z] hxyz
  have hval : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      OP.frame ((a : ℂ) • x + (b : ℂ) • y)
        = A 0 0 * a ^ 2 + 2 * A 0 1 * a * b + A 1 1 * b ^ 2 := by
    intro a b hab
    have hn : ‖(WithLp.toLp 2 ![a, b, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hab]
    have := hAf _ hn
    rw [realRestrict, realCombination_two] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hA.apply 0 1]
    ring
  have h10 : OP.frame x = A 0 0 := by
    have := hval 1 0 (by norm_num)
    simpa using this
  have h01 : OP.frame y = A 1 1 := by
    have := hval 0 1 (by norm_num)
    simpa using this
  have hcross : crossTerm OP.frame x y = A 0 1 := by
    have hs : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 + ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have := hval ((Real.sqrt 2)⁻¹) ((Real.sqrt 2)⁻¹) hs
    rw [crossTerm, invSqrtTwo, smul_add, this, h10, h01]
    linear_combination (A 0 0 + A 1 1 + 2 * A 0 1) / 2 * hs
  rw [hval α β hαβ, h10, h01, hcross]
  ring
end Gleason.ProjectionPackage
