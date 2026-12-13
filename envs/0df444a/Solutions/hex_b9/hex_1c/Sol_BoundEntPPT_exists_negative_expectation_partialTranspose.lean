-- Prove2me | solution 1 for BoundEntPPT.exists_negative_expectation_partialTranspose
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:20:56.049246+00:00
-- url     : https://prove2.me/submissions/1d2eec0a-b0f6-4e6e-9205-eaa277ec154c

import Mathlib
import Definitions.hex_f7.hex_17.Def_QAlgorithms_Papers_Independent_Information100_P04
open scoped Matrix ComplexOrder
open QAlgorithms.Papers.Independent.Information100.P04

theorem w14_BoundEntPPT_exists_negative_expectation_partialTranspose_gamma
    {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix (I × J) (I × J) ℂ) (A1 A2 : Matrix I I ℂ) (B1 B2 : Matrix J J ℂ) :
    gamma (Matrix.kronecker A1 B1 * X * Matrix.kronecker A2 B2) =
      Matrix.kronecker A1 B2.transpose * gamma X * Matrix.kronecker A2 B1.transpose := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [gamma, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring

theorem w14_BoundEntPPT_exists_negative_expectation_partialTranspose_herm
    {I J : Type*} (X : Matrix (I × J) (I × J) ℂ) (hX : X.IsHermitian) :
    (gamma X).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have := congrFun (congrFun hX (i, l)) (k, j)
  simpa [gamma, Matrix.conjTranspose_apply] using this

theorem solution {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix (I × J) (I × J) ℂ) (hX : X.IsHermitian)
    (PA : Matrix I I ℂ) (PB : Matrix J J ℂ)
    (hPA : PA.IsHermitian ∧ PA * PA = PA) (hPB : PB.IsHermitian ∧ PB * PB = PB)
    (h : ¬ (QAlgorithms.Papers.Independent.Information100.P04.gamma
      (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB)).PosSemidef) :
    (∃ ψ : I × J → ℂ, ∃ μ : ℝ, ψ ≠ 0 ∧ μ < 0 ∧
      QAlgorithms.Papers.Independent.Information100.P04.gamma
        (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) *ᵥ ψ = (μ : ℂ) • ψ) ∧
    ∀ ψ : I × J → ℂ, ∀ μ : ℝ, ψ ≠ 0 → μ < 0 →
      QAlgorithms.Papers.Independent.Information100.P04.gamma
        (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) *ᵥ ψ = (μ : ℂ) • ψ →
      (dotProduct (star ψ)
        (QAlgorithms.Papers.Independent.Information100.P04.gamma X *ᵥ ψ)).re < 0 := by
  classical
  have hkr : ∀ (A : Matrix I I ℂ) (B : Matrix J J ℂ), Matrix.kronecker A B = Matrix.kroneckerMap (· * ·) A B := fun _ _ => rfl
  have hKherm : (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB).IsHermitian := by
    have hK : (Matrix.kronecker PA PB).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [hkr, Matrix.conjTranspose_kronecker, hPA.1.eq, hPB.1.eq]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hK.eq, hX.eq, Matrix.mul_assoc]
  have hG' := w14_BoundEntPPT_exists_negative_expectation_partialTranspose_herm _ hKherm
  rw [w14_BoundEntPPT_exists_negative_expectation_partialTranspose_gamma] at h hG' ⊢
  set Q := Matrix.kronecker PA PB.transpose with hQdef
  set G := gamma X with hGdef
  have hQQ : Q * Q = Q := by
    rw [hQdef, hkr, ← Matrix.mul_kronecker_mul, hPA.2, ← Matrix.transpose_mul, hPB.2]
  have hQh : Q.conjTranspose = Q := by
    have hT : PB.transpose.conjTranspose = PB.transpose := by
      ext a b
      have := congrFun (congrFun hPB.1 b) a
      simpa [Matrix.conjTranspose_apply] using this
    rw [hQdef, hkr, Matrix.conjTranspose_kronecker, hPA.1.eq, hT]
  constructor
  · rw [hG'.posSemidef_iff_eigenvalues_nonneg] at h
    have : ∃ i, hG'.eigenvalues i < 0 := by
      by_contra hc
      push Not at hc
      exact h (fun i => hc i)
    obtain ⟨i, hi⟩ := this
    refine ⟨⇑(hG'.eigenvectorBasis i), hG'.eigenvalues i, ?_, hi, ?_⟩
    · intro h0
      have h1 := (hG'.eigenvectorBasis).orthonormal.ne_zero i
      apply h1
      ext x
      exact congrFun h0 x
    · rw [hG'.mulVec_eigenvectorBasis i]
      ext x; simp
  · intro ψ μ hψ hμ hev
    have hQψ : Q *ᵥ ψ = ψ := by
      have h1 : Q *ᵥ ((Q * G * Q) *ᵥ ψ) = (Q * G * Q) *ᵥ ψ := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
      rw [hev, Matrix.mulVec_smul] at h1
      have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne
      exact smul_right_injective _ hμ' h1
    have hstar : star ψ ᵥ* Q = star ψ := by
      have := Matrix.star_mulVec Q ψ
      rw [hQψ, hQh] at this
      exact this.symm
    have h2 : star ψ ⬝ᵥ (G *ᵥ ψ) = star ψ ⬝ᵥ ((Q * G * Q) *ᵥ ψ) := by
      have h3 : (Q * G * Q) *ᵥ ψ = Q *ᵥ (G *ᵥ ψ) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQψ]
      rw [h3, Matrix.dotProduct_mulVec (star ψ) Q, hstar]
    rw [h2, hev, dotProduct_smul]
    have hpos : 0 < star ψ ⬝ᵥ ψ := Matrix.dotProduct_star_self_pos_iff.2 hψ
    have hre : 0 < (star ψ ⬝ᵥ ψ).re := (Complex.pos_iff.1 hpos).1
    have him : (star ψ ⬝ᵥ ψ).im = 0 := (Complex.pos_iff.1 hpos).2.symm
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos hμ hre
