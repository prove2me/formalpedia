-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_31_sigma_algebra
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:36:26.294192+00:00
-- url     : https://prove2.me/submissions/2043f6db-0729-4e2d-870d-c2cd4217f14d

import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

theorem solution :
    (∀ σ₁ σ₂ σ₃ : ℂ, σ₁ + σ₂ + σ₃ ≠ 0 →
      1 + (2 * σ₁ / (σ₁ + σ₂ + σ₃) - 1) + (2 * σ₂ / (σ₁ + σ₂ + σ₃) - 1) +
        (2 * σ₃ / (σ₁ + σ₂ + σ₃) - 1) = 0) ∧
    (∀ σ₁ σ₂ σ₃ : ℂ, σ₁ ≠ 0 →
      σ₂ ^ 2 + σ₃ ^ 2 ≠ 0 ∨ σ₁ ^ 2 + σ₃ ^ 2 ≠ 0 ∨ σ₁ ^ 2 + σ₂ ^ 2 ≠ 0) ∧
    (∀ σi σj σk : ℂ, σi + σj + σk = 0 → σj * σk ≠ 0 → σj ^ 2 + σk ^ 2 ≠ σi ^ 2) ∧
    (∀ σ₁ σ₂ : ℂ, σ₁ + σ₂ + 0 = 0 → σ₂ = -σ₁) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ₁ σ₂ σ₃ hc
    field_simp
    ring
  · intro σ₁ σ₂ σ₃ h1
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨h23, h13, h12⟩ := h
    have : 2 * σ₁ ^ 2 = 0 := by linear_combination h13 + h12 - h23
    have : σ₁ ^ 2 = 0 := by
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      exact (mul_eq_zero.mp this).resolve_left h2
    exact h1 (pow_eq_zero_iff (by norm_num) |>.mp this)
  · intro σi σj σk hc hjk h
    have hi : σi = -(σj + σk) := by linear_combination hc
    apply hjk
    have : 2 * (σj * σk) = 0 := by rw [hi] at h; linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · intro σ₁ σ₂ h; linear_combination h
