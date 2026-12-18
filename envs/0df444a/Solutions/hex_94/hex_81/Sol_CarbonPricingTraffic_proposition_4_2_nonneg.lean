-- Prove2me | solution 1 for CarbonPricingTraffic.proposition_4_2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:53:04.063335+00:00
-- url     : https://prove2.me/submissions/42da1f82-cd85-4986-a4c3-d7087754ac6c

import Mathlib

theorem solution {P : Type} [Fintype P] (g : (P → ℝ) → (P → ℝ)) (κ : ℝ)
    (hκ : 0 ≤ κ) (hhom : ∀ α : ℝ, 0 < α → ∀ x, g (α • x) = α ^ κ • g x)
    (hfo : ∀ x y : P → ℝ, (∀ p, 0 ≤ x p) → (∀ p, 0 ≤ y p) →
      1 / (κ + 1) * (g x ⬝ᵥ x) + g x ⬝ᵥ (y - x) ≤ 1 / (κ + 1) * (g y ⬝ᵥ y))
    (hg0 : κ = 0 → ∀ x : P → ℝ, (∀ p, 0 ≤ x p) → ∀ p, 0 ≤ g x p) :
    (0 < κ → g 0 = 0) ∧ ∀ x : P → ℝ, (∀ p, 0 ≤ x p) → 0 ≤ 1 / (κ + 1) * (g x ⬝ᵥ x) := by
  have hz : 0 < κ → g 0 = 0 := by
    intro hpos
    have h2 := hhom 2 two_pos 0
    rw [smul_zero] at h2
    have hgt : 1 < (2:ℝ) ^ κ := Real.one_lt_rpow (by norm_num) hpos
    have : ((2:ℝ) ^ κ - 1) • g 0 = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · linarith
    · exact h
  refine ⟨hz, fun x hx => ?_⟩
  rcases hκ.lt_or_eq with hpos | hzero
  · have h := hfo 0 x (fun _ => le_rfl) hx
    rw [hz hpos] at h
    simpa using h
  · have hgx := hg0 hzero.symm x hx
    apply mul_nonneg (by rw [← hzero]; norm_num)
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hgx p) (hx p)
