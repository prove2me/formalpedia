-- Prove2me | solution 1 for FoundationsML.ModelSelection.regularization_path_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:56:34.673636+00:00
-- url     : https://prove2.me/submissions/09c2ad59-b6d9-479c-998d-7e681534079e

import Mathlib

theorem solution {H : Type*} (Remp Rreg : H → ℝ) (lam₁ lam₂ : ℝ) (h0 : 0 ≤ lam₁)
    (hlam : lam₁ < lam₂) (h₁ h₂ : H)
    (hmin₁ : ∀ h, Remp h₁ + lam₁ * Rreg h₁ ≤ Remp h + lam₁ * Rreg h)
    (hmin₂ : ∀ h, Remp h₂ + lam₂ * Rreg h₂ ≤ Remp h + lam₂ * Rreg h) :
    Rreg h₂ ≤ Rreg h₁ ∧ Remp h₁ ≤ Remp h₂ := by
  have a := hmin₁ h₂
  have b := hmin₂ h₁
  have hR : Rreg h₂ ≤ Rreg h₁ := by
    by_contra hc
    rw [not_le] at hc
    have : 0 < (lam₂ - lam₁) * (Rreg h₂ - Rreg h₁) := mul_pos (by linarith) (by linarith)
    nlinarith
  exact ⟨hR, by nlinarith [mul_le_mul_of_nonneg_left hR h0]⟩
