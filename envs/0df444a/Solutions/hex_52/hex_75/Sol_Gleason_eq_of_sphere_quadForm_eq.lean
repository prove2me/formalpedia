-- Prove2me | solution 1 for Gleason.eq_of_sphere_quadForm_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:59:29.695533+00:00
-- url     : https://prove2.me/submissions/8daa8c61-81d9-4444-9785-8b653a74359c

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_b9.hex_92.Thm_Gleason_star_smul_dotProduct_mulVec_smul
public import Theorems.hex_6d.hex_87.Thm_Gleason_ofReal_re_star_dotProduct_mulVec
public import Theorems.hex_e3.hex_b4.Thm_Gleason_exists_norm_one_smul_eq
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_72.hex_9c.Thm_Gleason_matrix_eq_zero_of_quadForm_zero
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian)
    (h : ∀ v : EuclideanSpace ℂ (Fin N), ‖v‖ = 1 →
      (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re = (star (⇑v) ⬝ᵥ (B *ᵥ ⇑v)).re) : A = B := by
  have hD : (A - B).IsHermitian := hA.sub hB
  have hsphere : ∀ v : EuclideanSpace ℂ (Fin N), ‖v‖ = 1 →
      star (⇑v) ⬝ᵥ ((A - B) *ᵥ ⇑v) = 0 := by
    intro v hv
    rw [← ofReal_re_star_dotProduct_mulVec hD, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
      h v hv, sub_self, Complex.ofReal_zero]
  have hall : ∀ x : Fin N → ℂ, star x ⬝ᵥ ((A - B) *ᵥ x) = 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    obtain ⟨r, v, _, hv, rfl⟩ := exists_norm_one_smul_eq hx
    rw [star_smul_dotProduct_mulVec_smul, hsphere v hv, mul_zero]
  exact sub_eq_zero.mp (matrix_eq_zero_of_quadForm_zero hall)
end Gleason
