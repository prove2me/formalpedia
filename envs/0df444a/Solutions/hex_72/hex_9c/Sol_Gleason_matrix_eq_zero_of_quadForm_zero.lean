-- Prove2me | solution 1 for Gleason.matrix_eq_zero_of_quadForm_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:36:03.534505+00:00
-- url     : https://prove2.me/submissions/2fd485ca-bb4f-462e-8da2-f84272dc7fad

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {D : Matrix (Fin N) (Fin N) ℂ}
    (hQ : ∀ x : Fin N → ℂ, star x ⬝ᵥ (D *ᵥ x) = 0) : D = 0 := by
  have hI : star (Complex.I) = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hB : ∀ u v : Fin N → ℂ, star u ⬝ᵥ (D *ᵥ v) = 0 := by
    intro u v
    have h1 := hQ (u + v)
    have h2 := hQ (u - v)
    have h3 := hQ (u + Complex.I • v)
    have h4 := hQ (u - Complex.I • v)
    simp only [star_add, star_sub, star_smul, hI, mulVec_add, mulVec_sub, Matrix.mulVec_smul,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, neg_mul] at h1 h2 h3 h4
    have key : (4 : ℂ) * (star u ⬝ᵥ (D *ᵥ v)) = 0 := by
      linear_combination h1 - h2 - Complex.I * h3 + Complex.I * h4
        + (2 * (star u ⬝ᵥ (D *ᵥ v)) - 2 * (star v ⬝ᵥ (D *ᵥ u))) * hII
    have h4ne : (4 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp key).resolve_left h4ne
  ext j k
  have hjk := hB (Pi.single j 1) (Pi.single k 1)
  rw [Matrix.mulVec_single_one] at hjk
  simpa [dotProduct, Matrix.col_apply, Pi.single_apply, Finset.sum_ite_eq', eq_comm] using hjk
end Gleason
