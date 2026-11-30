-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_31_zero_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:28:32.823881+00:00
-- url     : https://prove2.me/submissions/0053d39c-0de9-48c5-9bf9-40d6af3569f2

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem solution (σ₁ σ₂ σ₃ : ℂ) (ht h : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hht : ∀ a b c d : Fin 2, ht a b c d =
        if (a, b, c, d) = (1, 1, 0, 0) ∨ (a, b, c, d) = (0, 0, 1, 1) then σ₁
        else if (a, b, c, d) = (1, 0, 1, 0) ∨ (a, b, c, d) = (0, 1, 0, 1) then σ₂
        else if (a, b, c, d) = (1, 0, 0, 1) ∨ (a, b, c, d) = (0, 1, 1, 0) then σ₃
        else 0)
    (hh : ∀ x₁ x₂ x₃ x₄ : Fin 2, h x₁ x₂ x₃ x₄ =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        (-1 : ℂ) ^ (x₁.val * a.val + x₂.val * b.val + x₃.val * c.val + x₄.val * d.val) *
          ht a b c d) :
    ((∀ x₁ x₂ x₃ x₄ : Fin 2, (x₁.val + x₂.val + x₃.val + x₄.val) % 2 = 1 →
        h x₁ x₂ x₃ x₄ = 0) ∧
      h 0 0 0 0 = 2 * (σ₁ + σ₂ + σ₃) ∧ h 1 1 1 1 = 2 * (σ₁ + σ₂ + σ₃) ∧
      h 1 1 0 0 = 2 * (2 * σ₁ - (σ₁ + σ₂ + σ₃)) ∧ h 0 0 1 1 = 2 * (2 * σ₁ - (σ₁ + σ₂ + σ₃)) ∧
      h 1 0 1 0 = 2 * (2 * σ₂ - (σ₁ + σ₂ + σ₃)) ∧ h 0 1 0 1 = 2 * (2 * σ₂ - (σ₁ + σ₂ + σ₃)) ∧
      h 1 0 0 1 = 2 * (2 * σ₃ - (σ₁ + σ₂ + σ₃)) ∧ h 0 1 1 0 = 2 * (2 * σ₃ - (σ₁ + σ₂ + σ₃))) ∧
    (σ₂ = -σ₁ → σ₃ = 0 →
      ∀ x₁ x₂ x₃ x₄ : Fin 2, ht x₁ x₂ x₃ x₄ =
        σ₁ * (!![0, 1; (-1), 0] : Matrix (Fin 2) (Fin 2) ℂ) x₁ x₄ *
          (!![0, 1; (-1), 0] : Matrix (Fin 2) (Fin 2) ℂ) x₂ x₃) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x₁ x₂ x₃ x₄ hodd
    rw [hh]
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;> fin_cases x₄ <;>
      simp at hodd <;> simp [Fin.sum_univ_two, hht] <;> ring
  rotate_left 8
  · intro h2 h3 x₁ x₂ x₃ x₄
    rw [hht, h2, h3]
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;> fin_cases x₄ <;> simp
  all_goals (rw [hh]; simp [Fin.sum_univ_two, hht]; ring)
