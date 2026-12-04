-- Prove2me | solution 1 for NoStretch1PRS.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:15:08.543887+00:00
-- url     : https://prove2.me/submissions/89967d62-7604-4b80-acb1-34b565676477

import Mathlib


open Matrix
open scoped ComplexOrder

theorem solution (d : ℕ) (H : Matrix (Fin d) (Fin d) ℂ) (h0 : H.PosSemidef)
    (h1 : (1 - H).PosSemidef) (ϕ : Fin d → ℂ) (hϕ : star ϕ ⬝ᵥ ϕ = 1) :
    (star ϕ ⬝ᵥ (H *ᵥ ϕ)).re ^ 2 ≤
        (1 - (star ϕ ⬝ᵥ (NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • H) *ᵥ ϕ)).re) / 2 ∧
      (1 - (star ϕ ⬝ᵥ (NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • H) *ᵥ ϕ)).re) / 2 ≤
        Real.pi ^ 2 / 4 * (star ϕ ⬝ᵥ (H *ᵥ ϕ)).re := by
  have hH : H.IsHermitian := h0.1
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  set lam := hH.eigenvalues with hlam
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : H = U * diagonal (fun k => (lam k : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  set v := star U *ᵥ ϕ with hv
  have key : ∀ f : Fin d → ℂ, star ϕ ⬝ᵥ ((U * diagonal f * star U) *ᵥ ϕ) =
      ∑ k, f k * (Complex.normSq (v k) : ℂ) := by
    intro f
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have : star ϕ ᵥ* U = star v := by
      rw [hv, star_mulVec]
      exact congrArg _ (conjTranspose_conjTranspose U).symm
    rw [this, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_diagonal, Complex.normSq_eq_conj_mul_self]
    simp only [Pi.star_apply, RCLike.star_def]
    ring
  have hw : ∑ k, Complex.normSq (v k) = 1 := by
    have := key (fun _ => 1)
    rw [diagonal_one, Matrix.mul_one, hUU', one_mulVec, hϕ] at this
    simp only [one_mul] at this
    exact_mod_cast this.symm
  have hl0 : ∀ k, 0 ≤ lam k := fun k => h0.eigenvalues_nonneg k
  have hl1 : ∀ k, lam k ≤ 1 := by
    intro k
    set u := hH.eigenvectorBasis k
    have hu : star (⇑u) ⬝ᵥ ⇑u = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 k]
      simp
    have h := h1.re_dotProduct_nonneg (⇑u)
    rw [sub_mulVec, one_mulVec, hH.mulVec_eigenvectorBasis, dotProduct_sub, dotProduct_smul,
      hu] at h
    simp at h
    linarith
  set w : Fin d → ℝ := fun k => Complex.normSq (v k) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k => Complex.normSq_nonneg _
  have hp : (star ϕ ⬝ᵥ (H *ᵥ ϕ)).re = ∑ k, w k * lam k := by
    rw [hspec, key, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hUU'
  have hunit : IsUnit U := ⟨⟨U, star U, hUU', hUU⟩, rfl⟩
  have hE : NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • H) =
      U * diagonal (fun k => Complex.exp ((Real.pi : ℂ) * Complex.I * lam k)) * star U := by
    rw [hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hinv, Matrix.exp_conj _ _ hunit,
      ← diagonal_smul, Matrix.exp_diagonal]
    rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
    rfl
  have hq : (star ϕ ⬝ᵥ (NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • H) *ᵥ ϕ)).re =
      ∑ k, w k * Real.cos (Real.pi * lam k) := by
    rw [hE, key, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_mul_ofReal, show (Real.pi : ℂ) * Complex.I * lam k =
      ((Real.pi * lam k : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    ring
  rw [hp, hq]
  have hm : (1 - ∑ k, w k * Real.cos (Real.pi * lam k)) / 2 =
      ∑ k, w k * ((1 - Real.cos (Real.pi * lam k)) / 2) := by
    nth_rw 1 [← hw]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hlo : ∀ k, lam k ^ 2 ≤ (1 - Real.cos (Real.pi * lam k)) / 2 := by
    intro k
    have h2 := Real.mul_le_sin (x := Real.pi * lam k / 2)
      (by have := hl0 k; positivity) (by nlinarith [hl1 k, Real.pi_pos])
    have h3 : 2 / Real.pi * (Real.pi * lam k / 2) = lam k := by
      field_simp
    rw [h3] at h2
    have h4 : Real.cos (Real.pi * lam k) = 1 - 2 * Real.sin (Real.pi * lam k / 2) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * lam k / 2)
      have h5 := Real.cos_sq (Real.pi * lam k / 2)
      rw [show 2 * (Real.pi * lam k / 2) = Real.pi * lam k by ring] at h5
      nlinarith
    rw [h4]
    nlinarith [hl0 k]
  have hup : ∀ k, (1 - Real.cos (Real.pi * lam k)) / 2 ≤ Real.pi ^ 2 / 4 * lam k := by
    intro k
    have := Real.one_sub_sq_div_two_le_cos (x := Real.pi * lam k)
    have h6 : lam k ^ 2 ≤ lam k := by nlinarith [hl0 k, hl1 k]
    nlinarith [Real.pi_pos, sq_nonneg Real.pi]
  rw [hm]
  constructor
  · set p := ∑ k, w k * lam k
    have hvar : 0 ≤ ∑ k, w k * (lam k - p) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hw0 k) (sq_nonneg _)
    have hexp : ∑ k, w k * (lam k - p) ^ 2 = ∑ k, w k * lam k ^ 2 - p ^ 2 := by
      have : ∀ k, w k * (lam k - p) ^ 2 = w k * lam k ^ 2 - 2 * p * (w k * lam k) + p ^ 2 * w k :=
        fun k => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
      ring
    calc p ^ 2 ≤ ∑ k, w k * lam k ^ 2 := by linarith
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hlo k) (hw0 k)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (hup k) (hw0 k)
    linarith
