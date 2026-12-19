-- Prove2me | solution 1 for ProperEqExtensive.Sec4.argmax_mass_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:14:24.62203+00:00
-- url     : https://prove2.me/submissions/d89a02e1-5030-4232-8f24-0e3c8e5fc0be

import Mathlib

namespace ProperEqExtensive.Sec4

theorem argmax_mass_bounds' {κ : Type} [Fintype κ] (V : Finset (κ → ℝ))
    (hV : ∀ s ∈ V, ∀ k, s k = 0 ∨ s k = 1) (lam : (κ → ℝ) → ℝ) (hlam : ∀ s ∈ V, 0 ≤ lam s)
    (σ : κ) (s0 : κ → ℝ) (hs0 : s0 ∈ V) (hs0σ : s0 σ = 1)
    (hmax : ∀ s ∈ V, s σ = 1 → lam s ≤ lam s0) :
    lam s0 ≤ (∑ s ∈ V, lam s • s) σ ∧ (∑ s ∈ V, lam s • s) σ ≤ V.card * lam s0 := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ s ∈ V, 0 ≤ lam s * s σ := by
    intro s hs
    rcases hV s hs σ with h | h <;> rw [h] <;> simp [hlam s hs]
  constructor
  · have := Finset.single_le_sum hterm hs0
    simpa [hs0σ] using this
  · calc ∑ s ∈ V, lam s * s σ ≤ ∑ _s ∈ V, lam s0 := by
          apply Finset.sum_le_sum
          intro s hs
          rcases hV s hs σ with h | h
          · rw [h, mul_zero]; exact hlam s0 hs0
          · rw [h, mul_one]; exact hmax s hs h
      _ = V.card * lam s0 := by rw [Finset.sum_const, nsmul_eq_mul]

end ProperEqExtensive.Sec4

theorem solution {κ : Type} [Fintype κ] (V : Finset (κ → ℝ))
    (hV : ∀ s ∈ V, ∀ k, s k = 0 ∨ s k = 1) (lam : (κ → ℝ) → ℝ) (hlam : ∀ s ∈ V, 0 ≤ lam s)
    (σ : κ) (s0 : κ → ℝ) (hs0 : s0 ∈ V) (hs0σ : s0 σ = 1)
    (hmax : ∀ s ∈ V, s σ = 1 → lam s ≤ lam s0) :
    lam s0 ≤ (∑ s ∈ V, lam s • s) σ ∧ (∑ s ∈ V, lam s • s) σ ≤ V.card * lam s0 :=
  ProperEqExtensive.Sec4.argmax_mass_bounds' V hV lam hlam σ s0 hs0 hs0σ hmax
