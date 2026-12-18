-- Prove2me | solution 1 for PriorAgnosticAgg.bayes_from_reports
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:11:25.262812+00:00
-- url     : https://prove2.me/submissions/3a5b4d1a-5691-4c44-a551-559736eec594

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

lemma bayes_from_reports_aux (lam a₁ b₁ a₂ b₂ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hm₁ : 0 < (1 - lam) * a₁ + lam * b₁) (hm₂ : 0 < (1 - lam) * a₂ + lam * b₂) :
    wavg ((1 - lam) * a₁ * a₂) (lam * b₁ * b₂) 0 1 =
      wavg ((1 - lam) * a₁) (lam * b₁) 0 1 * wavg ((1 - lam) * a₂) (lam * b₂) 0 1 * (1 - lam) /
        (wavg ((1 - lam) * a₁) (lam * b₁) 0 1 * wavg ((1 - lam) * a₂) (lam * b₂) 0 1 * (1 - lam) +
          (1 - wavg ((1 - lam) * a₁) (lam * b₁) 0 1) * (1 - wavg ((1 - lam) * a₂) (lam * b₂) 0 1) * lam) := by
  have hl1' : 0 < 1 - lam := by linarith
  have x1 : wavg ((1 - lam) * a₁) (lam * b₁) 0 1 = lam * b₁ / ((1 - lam) * a₁ + lam * b₁) := by
    unfold wavg; ring_nf
  have x2 : wavg ((1 - lam) * a₂) (lam * b₂) 0 1 = lam * b₂ / ((1 - lam) * a₂ + lam * b₂) := by
    unfold wavg; ring_nf
  have y1 : 1 - lam * b₁ / ((1 - lam) * a₁ + lam * b₁) = (1 - lam) * a₁ / ((1 - lam) * a₁ + lam * b₁) := by
    field_simp; ring
  have y2 : 1 - lam * b₂ / ((1 - lam) * a₂ + lam * b₂) = (1 - lam) * a₂ / ((1 - lam) * a₂ + lam * b₂) := by
    field_simp; ring
  rw [x1, x2, y1, y2]
  unfold wavg
  rcases (show 0 ≤ (1 - lam) * a₁ * a₂ + lam * b₁ * b₂ by positivity).eq_or_lt with hD | hD
  · have e1 : (1 - lam) * a₁ * a₂ = 0 := by nlinarith [mul_nonneg (mul_nonneg hl1'.le ha₁) ha₂, mul_nonneg (mul_nonneg hl0.le hb₁) hb₂]
    have e2 : lam * b₁ * b₂ = 0 := by nlinarith [mul_nonneg (mul_nonneg hl1'.le ha₁) ha₂, mul_nonneg (mul_nonneg hl0.le hb₁) hb₂]
    have e3 : b₁ * b₂ = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · rcases mul_eq_zero.1 h with h | h; · linarith
        · simp [h]
      · simp [h]
    have e4 : a₁ * a₂ = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · rcases mul_eq_zero.1 h with h | h; · linarith
        · simp [h]
      · simp [h]
    rw [e1, e2]
    have : lam * b₁ / ((1 - lam) * a₁ + lam * b₁) * (lam * b₂ / ((1 - lam) * a₂ + lam * b₂)) * (1 - lam) = 0 := by
      rw [div_mul_div_comm, show lam * b₁ * (lam * b₂) = lam * lam * (b₁ * b₂) by ring, e3]; simp
    rw [this]; simp
  · have hden : lam * b₁ / ((1 - lam) * a₁ + lam * b₁) * (lam * b₂ / ((1 - lam) * a₂ + lam * b₂)) * (1 - lam) +
        (1 - lam) * a₁ / ((1 - lam) * a₁ + lam * b₁) * ((1 - lam) * a₂ / ((1 - lam) * a₂ + lam * b₂)) * lam =
        lam * (1 - lam) * ((1 - lam) * a₁ * a₂ + lam * b₁ * b₂) /
          (((1 - lam) * a₁ + lam * b₁) * ((1 - lam) * a₂ + lam * b₂)) := by
      field_simp; ring
    rw [hden, eq_div_iff (by positivity)]
    simp only [zero_mul, mul_one, zero_add]
    field_simp
    ring

theorem bayes_from_reports (lam u₁ v₁ u₂ v₂ : ℝ) (s₁ s₂ : Bool) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1)
    (hm₁ : 0 < (1 - lam) * lik u₁ s₁ + lam * lik v₁ s₁) (hm₂ : 0 < (1 - lam) * lik u₂ s₂ + lam * lik v₂ s₂) :
    wavg ((1 - lam) * lik u₁ s₁ * lik u₂ s₂) (lam * lik v₁ s₁ * lik v₂ s₂) 0 1 =
      wavg ((1 - lam) * lik u₁ s₁) (lam * lik v₁ s₁) 0 1 * wavg ((1 - lam) * lik u₂ s₂) (lam * lik v₂ s₂) 0 1 *
          (1 - lam) /
        (wavg ((1 - lam) * lik u₁ s₁) (lam * lik v₁ s₁) 0 1 * wavg ((1 - lam) * lik u₂ s₂) (lam * lik v₂ s₂) 0 1 *
            (1 - lam) +
          (1 - wavg ((1 - lam) * lik u₁ s₁) (lam * lik v₁ s₁) 0 1) *
            (1 - wavg ((1 - lam) * lik u₂ s₂) (lam * lik v₂ s₂) 0 1) * lam) := by
  have hl : ∀ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 → ∀ s, 0 ≤ lik u s := by
    intro u hu s; cases s <;> simp [lik] <;> linarith [hu.1, hu.2]
  exact bayes_from_reports_aux lam _ _ _ _ hl0 hl1 (hl _ hu₁ _) (hl _ hv₁ _) (hl _ hu₂ _) (hl _ hv₂ _) hm₁ hm₂

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (lam u₁ v₁ u₂ v₂ : ℝ) (s₁ s₂ : Bool) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1)
    (hm₁ : 0 < (1 - lam) * lik u₁ s₁ + lam * lik v₁ s₁) (hm₂ : 0 < (1 - lam) * lik u₂ s₂ + lam * lik v₂ s₂) :
    wavg ((1 - lam) * lik u₁ s₁ * lik u₂ s₂) (lam * lik v₁ s₁ * lik v₂ s₂) 0 1 =
      wavg ((1 - lam) * lik u₁ s₁) (lam * lik v₁ s₁) 0 1 * wavg ((1 - lam) * lik u₂ s₂) (lam * lik v₂ s₂) 0 1 *
          (1 - lam) /
        (wavg ((1 - lam) * lik u₁ s₁) (lam * lik v₁ s₁) 0 1 * wavg ((1 - lam) * lik u₂ s₂) (lam * lik v₂ s₂) 0 1 *
            (1 - lam) +
          (1 - wavg ((1 - lam) * lik u₁ s₁) (lam * lik v₁ s₁) 0 1) *
            (1 - wavg ((1 - lam) * lik u₂ s₂) (lam * lik v₂ s₂) 0 1) * lam) :=
  bayes_from_reports lam u₁ v₁ u₂ v₂ s₁ s₂ hl0 hl1 hu₁ hv₁ hu₂ hv₂ hm₁ hm₂
