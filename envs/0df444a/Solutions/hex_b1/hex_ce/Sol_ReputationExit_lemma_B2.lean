-- Prove2me | solution 1 for ReputationExit.lemma_B2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:51:11.407323+00:00
-- url     : https://prove2.me/submissions/f165b2f3-7412-45c8-9f76-73a061a7f3d1

import Mathlib

set_option autoImplicit false

open Set

theorem solution (b : ℕ → ℝ)
    (hbounded : ∃ B : ℝ, ∀ t, |b t| ≤ B)
    (hnonzero : ∃ t, b t ≠ 0)
    (hcross : ∃ T : ℕ, ∀ t, b t < 0 ↔ t < T)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Set.Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : δ₁ < δ₂) (hnonneg : 0 ≤ ∑' t : ℕ, δ₁ ^ t * b t) :
    0 < ∑' t : ℕ, δ₂ ^ t * b t := by
  obtain ⟨B, hB⟩ := hbounded
  obtain ⟨T, hT⟩ := hcross
  obtain ⟨t₀, ht₀⟩ := hnonzero
  have summ : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, Summable (fun t : ℕ => δ ^ t * b t) := by
    intro δ hδ
    refine Summable.of_norm_bounded (g := fun t : ℕ => B * δ ^ t)
      ((summable_geometric_of_lt_one hδ.1.le hδ.2).mul_left B) (fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hδ.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB t) (pow_nonneg hδ.1.le _)
  set r := δ₂ / δ₁ with hr
  have hr1 : 1 < r := by rw [hr, one_lt_div hδ₁.1]; exact hlt
  have hr0 : 0 < r := by linarith
  have hδ2eq : ∀ t : ℕ, δ₂ ^ t = r ^ t * δ₁ ^ t := by
    intro t; rw [← mul_pow, hr, div_mul_cancel₀ _ hδ₁.1.ne']
  -- termwise comparison `δ₂^t b_t ≥ r^T δ₁^t b_t`
  have term : ∀ t, r ^ T * (δ₁ ^ t * b t) ≤ δ₂ ^ t * b t := by
    intro t
    rw [hδ2eq]
    have hd : 0 < δ₁ ^ t := pow_pos hδ₁.1 t
    rcases lt_or_ge t T with h | h
    · have hb : b t < 0 := (hT t).mpr h
      have : r ^ t ≤ r ^ T := pow_le_pow_right₀ hr1.le h.le
      nlinarith [mul_le_mul_of_nonneg_right this hd.le]
    · have hb : 0 ≤ b t := by by_contra hc; push Not at hc; exact absurd ((hT t).mp hc) (by omega)
      have : r ^ T ≤ r ^ t := pow_le_pow_right₀ hr1.le h
      nlinarith [mul_le_mul_of_nonneg_right this hd.le]
  have hS1 := summ δ₁ hδ₁
  have hS2 := summ δ₂ hδ₂
  have hle : r ^ T * ∑' t, δ₁ ^ t * b t ≤ ∑' t, δ₂ ^ t * b t := by
    rw [← tsum_mul_left]; exact hS1.mul_left _ |>.tsum_le_tsum term hS2
  have hbase : 0 ≤ r ^ T * ∑' t, δ₁ ^ t * b t := mul_nonneg (pow_nonneg hr0.le _) hnonneg
  by_cases hex : ∃ t, t ≠ T ∧ b t ≠ 0
  · obtain ⟨t₁, ht₁T, ht₁⟩ := hex
    have hstrict : r ^ T * (δ₁ ^ t₁ * b t₁) < δ₂ ^ t₁ * b t₁ := by
      rw [hδ2eq]
      have hd : 0 < δ₁ ^ t₁ := pow_pos hδ₁.1 t₁
      rcases lt_or_gt_of_ne ht₁T with h | h
      · have hb : b t₁ < 0 := (hT t₁).mpr h
        have : r ^ t₁ < r ^ T := pow_lt_pow_right₀ hr1 h
        have := mul_lt_mul_of_pos_right this hd
        nlinarith
      · have hb : 0 ≤ b t₁ := by
          by_contra hc; push Not at hc; exact absurd ((hT t₁).mp hc) (by omega)
        have hb' : 0 < b t₁ := lt_of_le_of_ne hb (Ne.symm ht₁)
        have : r ^ T < r ^ t₁ := pow_lt_pow_right₀ hr1 h
        have := mul_lt_mul_of_pos_right this hd
        nlinarith
    have hlt' : r ^ T * ∑' t, δ₁ ^ t * b t < ∑' t, δ₂ ^ t * b t := by
      rw [← tsum_mul_left]; exact (hS1.mul_left _).tsum_lt_tsum term hstrict hS2
    linarith
  · push Not at hex
    have hbT : b T ≠ 0 := by
      by_contra hc
      apply ht₀
      by_cases h : t₀ = T
      · rw [h]; exact hc
      · exact hex t₀ h
    have hbT' : 0 < b T := by
      have : 0 ≤ b T := by by_contra hc; push Not at hc; exact absurd ((hT T).mp hc) (lt_irrefl _)
      exact lt_of_le_of_ne this (Ne.symm hbT)
    have : ∑' t, δ₂ ^ t * b t = δ₂ ^ T * b T := by
      rw [tsum_eq_single T]
      intro t ht; rw [hex t ht, mul_zero]
    rw [this]
    exact mul_pos (pow_pos hδ₂.1 T) hbT'
