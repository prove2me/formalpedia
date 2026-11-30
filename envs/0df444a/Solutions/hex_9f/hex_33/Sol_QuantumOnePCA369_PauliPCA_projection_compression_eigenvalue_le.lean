-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.projection_compression_eigenvalue_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:24.693468+00:00
-- url     : https://prove2.me/submissions/2c0f4fa8-2bd3-48b9-b027-1d7d2643c5b2

import Mathlib
import Theorems.hex_8c.hex_ac.Thm_QuantumOnePCA369_PauliPCA_hermitian_courant_fischer
open Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA.PQaux
open QuantumOnePCA369.PauliPCA
lemma normsq_re_eq {n : Type} [Fintype n] (x : n → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
  simp [dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
lemma normsq_re_nonneg {n : Type} [Fintype n] (x : n → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  rw [normsq_re_eq]; exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
lemma normsq_re_pos {n : Type} [Fintype n] (x : n → ℂ) (hx0 : x ≠ 0) : 0 < (star x ⬝ᵥ x).re := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (funext h)
  rw [normsq_re_eq]
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩
lemma conj_form {n : Type} [Fintype n] [DecidableEq n] (B P : Matrix n n ℂ) (x : n → ℂ) :
    star (P *ᵥ x) ⬝ᵥ (B *ᵥ (P *ᵥ x)) = star x ⬝ᵥ ((Pᴴ * B * P) *ᵥ x) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
lemma eig_nonneg {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hpsd : A.PosSemidef)
    (hA : A.IsHermitian) (j : Fin (Fintype.card n)) : 0 ≤ hA.eigenvalues₀ j := by
  obtain ⟨h1, -⟩ := hermitian_courant_fischer A hA j
  obtain ⟨x, -, hx0, hx⟩ := h1 ⊤ (by rw [finrank_top, Module.finrank_fintype_fun_eq_card]; omega)
  have h0 : 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
    have := hpsd.dotProduct_mulVec_nonneg x
    exact (Complex.nonneg_iff.1 this).1
  have hp := normsq_re_pos x hx0
  by_contra hneg; push Not at hneg
  nlinarith
theorem projection_compression_eigenvalue_le {n : Type} [Fintype n] [DecidableEq n]
    (A P : Matrix n n ℂ) (hpsd : A.PosSemidef) (hP : Pᴴ = P) (hPP : P * P = P)
    (hA : A.IsHermitian) (hPAP : (P * A * P).IsHermitian) (j : Fin (Fintype.card n)) :
    hPAP.eigenvalues₀ j ≤ hA.eigenvalues₀ j := by
  have ha := eig_nonneg A hpsd hA j
  by_cases hμ : hPAP.eigenvalues₀ j ≤ 0
  · linarith
  push Not at hμ
  obtain ⟨-, ⟨W, hWdim, hW⟩⟩ := hermitian_courant_fischer (P * A * P) hPAP j
  obtain ⟨h1, -⟩ := hermitian_courant_fischer A hA j
  have hq : ∀ x, star (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) = star x ⬝ᵥ ((P * A * P) *ᵥ x) := by
    intro x; rw [conj_form, hP]
  have hinj : Function.Injective (P.mulVecLin.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hPx : P *ᵥ (x : n → ℂ) = 0 := by simpa [mulVecLin_apply] using hx
    have hxW := hW x x.2
    rw [← hq, hPx] at hxW
    simp only [mulVec_zero, dotProduct_zero, Complex.zero_re] at hxW
    by_contra hne
    have hx0 : (x : n → ℂ) ≠ 0 := by
      intro h; apply hne; exact Subtype.ext h
    have := normsq_re_pos _ hx0
    nlinarith
  have hdim : Module.finrank ℂ (W.map P.mulVecLin) = (j : ℕ) + 1 := by
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, hWdim]
  obtain ⟨y, hyW, hy0, hy⟩ := h1 (W.map P.mulVecLin) (by omega)
  obtain ⟨x, hxW, rfl⟩ := hyW
  have hx := hW x hxW
  simp only [mulVecLin_apply] at hy hy0
  rw [hq] at hy
  have hnorm : (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
    have e1 : star (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = star x ⬝ᵥ (P *ᵥ x) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hP, hPP]
    have e2 : star ((1 - P) *ᵥ x) ⬝ᵥ ((1 - P) *ᵥ x) = star x ⬝ᵥ x - star x ⬝ᵥ (P *ᵥ x) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_sub, conjTranspose_one, hP]
      have : (1 - P) * (1 - P) = 1 - P := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP]; simp
      rw [this, sub_mulVec, one_mulVec, dotProduct_sub]
    have := normsq_re_nonneg ((1 - P) *ᵥ x)
    rw [e2, Complex.sub_re] at this
    rw [e1]; linarith
  have hx0 : x ≠ 0 := by rintro rfl; simp at hy0
  have hpos := normsq_re_pos x hx0
  have hPpos := normsq_re_nonneg (P *ᵥ x)
  nlinarith [mul_le_mul_of_nonneg_left hnorm ha]
end QuantumOnePCA369.PauliPCA.PQaux
open Matrix ComplexOrder in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ), A.PosSemidef → Pᴴ = P → P * P = P → ∀ (hA : A.IsHermitian) (hPAP : (P * A * P).IsHermitian) (j : Fin (Fintype.card n)), hPAP.eigenvalues₀ j ≤ hA.eigenvalues₀ j := by
  intro n _ _ A P hpsd hP hPP hA hPAP j
  exact QuantumOnePCA369.PauliPCA.PQaux.projection_compression_eigenvalue_le A P hpsd hP hPP hA hPAP j
