-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_3_min_paths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:27.077182+00:00
-- url     : https://prove2.me/submissions/68513861-8f0f-4db9-967d-83b854cd96b2

import Mathlib

theorem solution :
    (∀ τp τq wp wq α Δ m : ℝ, 0 < m → m ≤ wp - wq → τq - τp ≤ Δ → 0 ≤ Δ → Δ / m < α →
      ¬ (τp + α * wp ≤ τq + α * wq)) ∧
    (∀ {P : Type} [Fintype P] (w x y : P → ℝ) (h d : ℝ), (∀ p, h ≤ w p) → (∀ p, 0 ≤ x p) →
      ∑ p, x p = d → (∀ p, 0 < x p → w p = h) → (∀ p, 0 ≤ y p) → ∑ p, y p = d →
      ∑ p, w p * x p = d * h ∧ ∑ p, w p * x p ≤ ∑ p, w p * y p) := by
  refine ⟨fun τp τq wp wq α Δ m hm hgap hτ hΔ hα heq => ?_,
    fun w x y h d hmin hx0 hxd hsupp hy0 hyd => ?_⟩
  · have hαpos : 0 < α := lt_of_le_of_lt (div_nonneg hΔ hm.le) hα
    have h1 : Δ < α * m := by rwa [div_lt_iff₀ hm] at hα
    have h2 : α * m ≤ α * (wp - wq) := mul_le_mul_of_nonneg_left hgap hαpos.le
    nlinarith
  · have e : ∑ p, w p * x p = ∑ p, h * x p := Finset.sum_congr rfl fun p _ => by
      rcases (hx0 p).lt_or_eq with hp | hp
      · rw [hsupp p hp]
      · rw [← hp]; ring
    have e2 : ∑ p, w p * x p = d * h := by
      rw [e, ← Finset.mul_sum, hxd]; ring
    refine ⟨e2, ?_⟩
    rw [e2]
    have : ∑ p, h * y p ≤ ∑ p, w p * y p :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hmin p) (hy0 p)
    rw [← Finset.mul_sum, hyd] at this
    linarith
