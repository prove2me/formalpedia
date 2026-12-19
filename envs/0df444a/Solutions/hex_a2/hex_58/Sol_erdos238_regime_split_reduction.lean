-- Prove2me | solution 1 for erdos238_regime_split_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:26:33.951217+00:00
-- url     : https://prove2.me/submissions/d7e40c79-af98-4451-bff0-6119a253d02e

import Mathlib

open Filter Real

theorem solution
    (h₁ : ∀ c₁ : ℝ, 0 < c₁ → ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
      c₁ * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
      ∧ ∀ i : Fin (k - 1), 1 < (m + i.1 + 1).nth Nat.Prime - (m + i.1).nth Nat.Prime)
    (h₂ : ∀ c₁ c₂ : ℕ, 0 < c₁ → 2 ≤ c₂ → ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
      (c₁ : ℝ) * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
      ∧ ∀ i : Fin (k - 1), c₂ < (m + i.1 + 1).nth Nat.Prime - (m + i.1).nth Nat.Prime) :
    ∀ᵉ (c₁ > 0) (c₂ > 0), ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
      c₁ * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
      ∧ ∀ i : Fin (k - 1), c₂ < (m + i.1 + 1).nth Nat.Prime - (m + i.1).nth Nat.Prime := by
  intro c₁ hc₁ c₂ hc₂
  by_cases h1 : c₂ = 1
  · subst h1
    exact h₁ c₁ hc₁
  · have hc₂' : 2 ≤ c₂ := by omega
    have hc₁' : 0 < ⌈c₁⌉₊ := Nat.ceil_pos.mpr hc₁
    filter_upwards [h₂ ⌈c₁⌉₊ c₂ hc₁' hc₂', eventually_ge_atTop 1] with x hx hx1
    obtain ⟨k, hk, f, m, hf, hg⟩ := hx
    refine ⟨k, lt_of_le_of_lt ?_ hk, f, m, hf, hg⟩
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil c₁) (Real.log_nonneg hx1)
