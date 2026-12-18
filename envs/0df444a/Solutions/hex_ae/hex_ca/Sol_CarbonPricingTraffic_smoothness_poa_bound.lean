-- Prove2me | solution 1 for CarbonPricingTraffic.smoothness_poa_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:52:32.213924+00:00
-- url     : https://prove2.me/submissions/42d1eac6-5406-4317-8395-48ba61b5f477

import Mathlib

theorem solution {P : Type} [Fintype P] (F : Set (P → ℝ))
    (τ : (P → ℝ) → P → ℝ) (α β : ℝ) (hα : 0 < α) (hβ : β < 1) :
    ((∀ x ∈ F, ∀ y ∈ F, ∑ p, τ x p * y p ≤ α * ∑ p, τ y p * y p + β * ∑ p, τ x p * x p) →
      ∀ x ∈ F, (∀ z ∈ F, 0 ≤ ∑ p, τ x p * (z p - x p)) → ∀ y ∈ F,
        α * ∑ p, τ y p * y p ≥ ∑ p, τ x p * (y p - β * x p) ∧
        ∑ p, τ x p * (y p - β * x p) =
          ∑ p, τ x p * (y p - x p) + (1 - β) * ∑ p, τ x p * x p ∧
        (1 - β) * ∑ p, τ x p * x p ≤ α * ∑ p, τ y p * y p ∧
        ∑ p, τ x p * x p ≤ α / (1 - β) * ∑ p, τ y p * y p) ∧
    ((∀ x ∈ F, ∀ y ∈ F, ∑ p, (τ x p - τ y p) * y p ≤ β * ∑ p, τ x p * x p) →
      ∀ x ∈ F, ∀ y ∈ F, ∑ p, τ x p * y p ≤ 1 * ∑ p, τ y p * y p + β * ∑ p, τ x p * x p) := by
  refine ⟨fun hsm x hx hvi y hy => ?_, fun hb x hx y hy => ?_⟩
  · have e1 : ∑ p, τ x p * (y p - β * x p) = ∑ p, τ x p * y p - β * ∑ p, τ x p * x p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ p, τ x p * (y p - β * x p) =
        ∑ p, τ x p * (y p - x p) + (1 - β) * ∑ p, τ x p * x p := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have h1 := hsm x hx y hy
    have h2 := hvi y hy
    have h3 : (1 - β) * ∑ p, τ x p * x p ≤ α * ∑ p, τ y p * y p := by linarith
    refine ⟨by linarith, e2, h3, ?_⟩
    have hpos : 0 < 1 - β := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  · have e : ∑ p, (τ x p - τ y p) * y p = ∑ p, τ x p * y p - ∑ p, τ y p * y p := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have := hb x hx y hy
    linarith
