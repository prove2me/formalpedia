-- Prove2me | solution 1 for CompNonlocal.lemma_16_randomized_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:34:08.404378+00:00
-- url     : https://prove2.me/submissions/af301d77-0d4a-4614-beb8-bf6d1bfa1d35

import Mathlib

set_option autoImplicit false

open MeasureTheory

theorem w14_CompNonlocal_lemma_16_randomized_normalization_int
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ‖(n : EuclideanSpace ℝ (Fin 3)) - r‖ ^ 2) μ := by
  have hc : Continuous (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ‖(n : EuclideanSpace ℝ (Fin 3)) - r‖ ^ 2) := by fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable ((1 + ‖r‖) ^ 2) ?_
  refine Filter.Eventually.of_forall fun n => ?_
  have hn : ‖(n : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    have := n.2; simpa using this
  have h1 : ‖(n : EuclideanSpace ℝ (Fin 3)) - r‖ ≤ 1 + ‖r‖ := by
    calc _ ≤ ‖(n : EuclideanSpace ℝ (Fin 3))‖ + ‖r‖ := norm_sub_le _ _
      _ = 1 + ‖r‖ := by rw [hn]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem solution :
    (∀ q r : EuclideanSpace ℝ (Fin 3), ‖r‖ = 1 →
      (if q = 0 then
          (1 / 2) * ‖EuclideanSpace.single 2 (1 : ℝ) - r‖ ^ 2 +
            (1 / 2) * ‖-EuclideanSpace.single 2 (1 : ℝ) - r‖ ^ 2
        else
          ((1 + min 1 (‖q‖ * (‖q‖ + 2))) / 2) * ‖‖q‖⁻¹ • q - r‖ ^ 2 +
            ((1 - min 1 (‖q‖ * (‖q‖ + 2))) / 2) * ‖-(‖q‖⁻¹ • q) - r‖ ^ 2) ≤
        2 * ‖q - r‖ ^ 2) ∧
    ∀ K : EuclideanSpace ℝ (Fin 3) → Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ q, IsProbabilityMeasure (K q)) → ∀ c : ℝ, c < 2 →
        ∃ q r : EuclideanSpace ℝ (Fin 3), ‖r‖ = 1 ∧
          c * ‖q - r‖ ^ 2 < ∫ n, ‖(n : EuclideanSpace ℝ (Fin 3)) - r‖ ^ 2 ∂(K q) := by
  have key : ∀ u r : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖r‖ = 1 →
      ‖u - r‖ ^ 2 = 2 - 2 * inner ℝ u r ∧ ‖-u - r‖ ^ 2 = 2 + 2 * inner ℝ u r := by
    intro u r hu hr
    constructor
    · rw [norm_sub_sq_real, hu, hr]; ring
    · rw [norm_sub_sq_real, norm_neg, hu, hr, inner_neg_left]; ring
  constructor
  · intro q r hr
    split_ifs with hq
    · have he : ‖(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
      obtain ⟨h1, h2⟩ := key _ r he hr
      rw [h1, h2, hq, zero_sub, norm_neg, hr]; linarith
    · have hρ : 0 < ‖q‖ := norm_pos_iff.mpr hq
      set ρ := ‖q‖ with hρdef
      have hu : ‖ρ⁻¹ • q‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
        exact inv_mul_cancel₀ hρ.ne'
      obtain ⟨h1, h2⟩ := key _ r hu hr
      rw [h1, h2]
      set s := inner ℝ (ρ⁻¹ • q) r with hs
      have hsabs : |s| ≤ 1 := by
        have := abs_real_inner_le_norm (ρ⁻¹ • q) r
        rwa [hu, hr, mul_one] at this
      have hqr : inner ℝ q r = ρ * s := by
        rw [hs, inner_smul_left]; simp; field_simp
      have hRHS : ‖q - r‖ ^ 2 = ρ ^ 2 - 2 * (ρ * s) + 1 := by
        rw [norm_sub_sq_real, hr, ← hqr]; ring
      rw [hRHS]
      obtain ⟨hs1, hs2⟩ := abs_le.mp hsabs
      rcases le_total 1 (ρ * (ρ + 2)) with h | h
      · rw [min_eq_left h]
        nlinarith [mul_nonneg hρ.le (by linarith : (0:ℝ) ≤ 1 - s), mul_nonneg hρ.le (by linarith : (0:ℝ) ≤ 1 + s), sq_nonneg (ρ - 1)]
      · rw [min_eq_right h]
        nlinarith [mul_nonneg (sq_nonneg ρ) (by linarith : (0:ℝ) ≤ 1 + s)]
  · intro K hK c hc
    haveI := hK 0
    set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ) with he
    have hen : ‖e‖ = 1 := by simp [he]
    have hi1 := w14_CompNonlocal_lemma_16_randomized_normalization_int (K 0) e
    have hi2 := w14_CompNonlocal_lemma_16_randomized_normalization_int (K 0) (-e)
    have hsum : ∫ n, ‖(n : EuclideanSpace ℝ (Fin 3)) - e‖ ^ 2 ∂(K 0) +
        ∫ n, ‖(n : EuclideanSpace ℝ (Fin 3)) - (-e)‖ ^ 2 ∂(K 0) = 4 := by
      rw [← integral_add hi1 hi2]
      have : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖(n : EuclideanSpace ℝ (Fin 3)) - e‖ ^ 2 + ‖(n : EuclideanSpace ℝ (Fin 3)) - (-e)‖ ^ 2 = 4 := by
        intro n
        have hn : ‖(n : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
          have := n.2; simpa using this
        rw [norm_sub_sq_real, norm_sub_sq_real, norm_neg, hn, hen, inner_neg_right]; ring
      simp only [this]
      simp
    rcases le_total 2 (∫ n, ‖(n : EuclideanSpace ℝ (Fin 3)) - e‖ ^ 2 ∂(K 0)) with h | h
    · refine ⟨0, e, hen, ?_⟩
      rw [zero_sub, norm_neg, hen]; linarith
    · refine ⟨0, -e, by rw [norm_neg, hen], ?_⟩
      rw [zero_sub, norm_neg, norm_neg, hen]; linarith
