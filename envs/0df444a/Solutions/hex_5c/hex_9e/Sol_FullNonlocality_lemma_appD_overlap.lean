-- Prove2me | solution 1 for FullNonlocality.lemma_appD_overlap
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:28:07.699888+00:00
-- url     : https://prove2.me/submissions/e060798a-f1dc-4778-940c-6844f8493beb

import Mathlib
import Definitions.hex_65.hex_a5.Def_FullNonlocality_IsMUBFamily
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt
import Definitions.hex_87.hex_2f.Def_FullNonlocality_MUBPostMeas

set_option autoImplicit false

open Matrix

open FullNonlocality
/-- Lemma (Appendix D) (arXiv:2604.26605v1, Eq. (D3), p. 12): when Alice measures
`|ψ⟩ = ∑_i √λ_i |ii⟩` along `n` mutually unbiased bases whose first is the Schmidt basis, Bob's
post-measurement vectors (D2) satisfy, for `x' > x`,
`|⟨ψ^B_{a|x}|ψ^B_{a'|x'}⟩| ≤ √λ_max` if `x` is the first setting, and otherwise
`|⟨ψ^B_{a|x}|ψ^B_{a'|x'}⟩| ≤ min_{λ ∈ {λ_j}} f(λ) ≤ 1 − (d − √d) λ_min`. -/
theorem solution (n d : ℕ) (hn : 1 ≤ n) (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam)
    (e : Fin n → Fin d → Fin d → ℂ) (he : IsMUBFamily e)
    (he0 : ∀ a, e ⟨0, hn⟩ a = Pi.single a 1) :
    ∀ x x' : Fin n, x < x' → ∀ a a' : Fin d,
      (x.val = 0 →
        ‖star (postMeasVecD lam e x a) ⬝ᵥ postMeasVecD lam e x' a'‖ ≤ Real.sqrt (lamMax lam)) ∧
      (x.val ≠ 0 →
        ‖star (postMeasVecD lam e x a) ⬝ᵥ postMeasVecD lam e x' a'‖ ≤
            ⨅ j, overlapFun lam (lam j) ∧
          ⨅ j, overlapFun lam (lam j) ≤ 1 - ((d : ℝ) - Real.sqrt d) * lamMin lam) := by
  intro x x' hxx' a a'
  have hlam0 := hlam.1
  have hsum := hlam.2
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hsum
    · exact h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdR.le
  have hsdpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hstar1 : ∀ j : Fin d, star (Pi.single j (1 : ℂ) : Fin d → ℂ) = (Pi.single j (1 : ℂ) : Fin d → ℂ) := by
    intro j; ext k; simp only [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp
  -- entries of a basis other than the Schmidt basis have modulus `1/√d`
  have hent : ∀ y : Fin n, y.val ≠ 0 → ∀ b j, ‖e y b j‖ = 1 / Real.sqrt d := by
    intro y hy b j
    have hne : (⟨0, hn⟩ : Fin n) ≠ y := fun h => hy (by rw [← h])
    have h := he.2 ⟨0, hn⟩ y hne j b
    rw [he0 j, hstar1, single_dotProduct, one_mul] at h
    rw [← Real.sqrt_sq (norm_nonneg (e y b j)), h, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hx'0 : x.val = 0 → x'.val ≠ 0 := by
    intro hx; have := Fin.lt_def.mp hxx'; omega
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hx' : x'.val ≠ 0 := hx'0 hx
    have hP : postMeasVecD lam e x a = Pi.single a 1 := by unfold postMeasVecD; rw [if_pos hx]
    have hQ : postMeasVecD lam e x' a' =
        fun j => (Real.sqrt (lam j) : ℂ) * (Real.sqrt d : ℂ) * star (e x' a' j) := by
      unfold postMeasVecD; rw [if_neg hx']
    rw [hP, hQ, hstar1, single_dotProduct, one_mul]
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      hent x' hx' a' a, mul_assoc, mul_one_div_cancel hsdpos.ne', mul_one]
    exact Real.sqrt_le_sqrt (le_ciSup (Set.finite_range lam).bddAbove a)
  · have hx' : x'.val ≠ 0 := by have := Fin.lt_def.mp hxx'; omega
    have hne : x ≠ x' := ne_of_lt hxx'
    have hP : postMeasVecD lam e x a =
        fun j => (Real.sqrt (lam j) : ℂ) * (Real.sqrt d : ℂ) * star (e x a j) := by
      unfold postMeasVecD; rw [if_neg hx]
    have hQ : postMeasVecD lam e x' a' =
        fun j => (Real.sqrt (lam j) : ℂ) * (Real.sqrt d : ℂ) * star (e x' a' j) := by
      unfold postMeasVecD; rw [if_neg hx']
    have hIP : star (postMeasVecD lam e x a) ⬝ᵥ postMeasVecD lam e x' a' =
        ∑ j, ((lam j * d : ℝ) : ℂ) * (e x a j * star (e x' a' j)) := by
      rw [hP, hQ]
      simp only [dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl
      intro j _
      have h1 : (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) = (lam j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam0 j)]
      have h2 : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
        rw [← Complex.ofReal_mul, hsd]; simp
      have hr : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
      rw [star_mul', star_mul', star_star, hr, hr]
      calc _ = ((Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ)) *
            ((Real.sqrt d : ℂ) * (Real.sqrt d : ℂ)) * (e x a j * star (e x' a' j)) := by ring
        _ = _ := by rw [h1, h2]; push_cast; ring
    rw [hIP]
    have hu : ∀ j, ‖e x a j‖ = 1 / Real.sqrt d := fun j => hent x hx a j
    have hw : ∀ j, ‖e x' a' j‖ = 1 / Real.sqrt d := fun j => hent x' hx' a' j
    have hmub : ‖∑ j, e x a j * star (e x' a' j)‖ = 1 / Real.sqrt d := by
      have h := he.2 x x' hne a a'
      have hconj : ∑ j, e x a j * star (e x' a' j) = star (star (e x a) ⬝ᵥ e x' a') := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      rw [hconj, norm_star, ← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_div zero_le_one,
        Real.sqrt_one]
    have hinv : (1 / Real.sqrt d) * (1 / Real.sqrt d) = 1 / d := by
      rw [div_mul_div_comm, one_mul, hsd]
    have hbound : ∀ k, ‖∑ j, ((lam j * d : ℝ) : ℂ) * (e x a j * star (e x' a' j))‖ ≤
        overlapFun lam (lam k) := by
      intro k
      have hsplit : ∑ j, ((lam j * d : ℝ) : ℂ) * (e x a j * star (e x' a' j)) =
          ∑ j, (((lam j - lam k) * d : ℝ) : ℂ) * (e x a j * star (e x' a' j)) +
            ((lam k * d : ℝ) : ℂ) * ∑ j, e x a j * star (e x' a' j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; push_cast; ring
      rw [hsplit]
      unfold overlapFun
      refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
      · refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_mul, norm_mul, norm_star, hu, hw, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos hdR, mul_assoc, hinv]
        field_simp
      · rw [norm_mul, hmub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hlam0 k) hdR.le)]
        have hdd : (d : ℝ) * (1 / Real.sqrt d) = Real.sqrt d := by
          calc (d : ℝ) * (1 / Real.sqrt d) = (Real.sqrt d * Real.sqrt d) * (1 / Real.sqrt d) := by
                rw [hsd]
            _ = Real.sqrt d := by field_simp
        rw [mul_assoc, hdd]
    refine ⟨le_ciInf hbound, ?_⟩
    obtain ⟨j0, hj0⟩ := exists_eq_ciInf_of_finite (f := lam)
    have hmin : ∀ i, lam j0 ≤ lam i := by
      intro i; rw [hj0]; exact ciInf_le (Set.finite_range lam).bddBelow i
    calc (⨅ j, overlapFun lam (lam j)) ≤ overlapFun lam (lam j0) :=
          ciInf_le (Set.finite_range _).bddBelow j0
      _ = 1 - ((d : ℝ) - Real.sqrt d) * lamMin lam := by
        unfold overlapFun lamMin
        rw [← hj0]
        have habs : ∀ i, |lam i - lam j0| = lam i - lam j0 := fun i =>
          abs_of_nonneg (by linarith [hmin i])
        simp only [habs]
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
