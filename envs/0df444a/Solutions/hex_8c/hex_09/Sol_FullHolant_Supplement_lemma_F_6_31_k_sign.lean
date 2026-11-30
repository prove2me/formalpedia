-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_31_k_sign
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:08:08.894305+00:00
-- url     : https://prove2.me/submissions/a892fe23-d87b-4ac1-be28-6ccd732856d2

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem solution (p e₁ e₂ e₃ : ℂ) (h : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hh : ∀ x₁ x₂ x₃ x₄ : Fin 2, h x₁ x₂ x₃ x₄ =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        (-1 : ℂ) ^ (x₁.val * a.val + x₂.val * b.val + x₃.val * c.val + x₄.val * d.val) *
        (if (a, b, c, d) = (0, 0, 0, 0) ∨ (a, b, c, d) = (1, 1, 1, 1) then p
         else if (a, b, c, d) = (1, 1, 0, 0) ∨ (a, b, c, d) = (0, 0, 1, 1) then -p * e₁
         else if (a, b, c, d) = (1, 0, 1, 0) ∨ (a, b, c, d) = (0, 1, 0, 1) then -p * e₂
         else if (a, b, c, d) = (1, 0, 0, 1) ∨ (a, b, c, d) = (0, 1, 1, 0) then -p * e₃
         else 0)) :
    (∀ x₁ x₂ x₃ x₄ : Fin 2, (x₁.val + x₂.val + x₃.val + x₄.val) % 2 = 1 →
        h x₁ x₂ x₃ x₄ = 0) ∧
    h 0 0 0 0 = 2 * p * (1 - (e₁ + e₂ + e₃)) ∧
    h 1 1 1 1 = 2 * p * (1 - (e₁ + e₂ + e₃)) ∧
    h 1 1 0 0 = 2 * p * (1 - e₁ + e₂ + e₃) ∧ h 0 0 1 1 = 2 * p * (1 - e₁ + e₂ + e₃) ∧
    h 1 0 1 0 = 2 * p * (1 + e₁ - e₂ + e₃) ∧ h 0 1 0 1 = 2 * p * (1 + e₁ - e₂ + e₃) ∧
    h 1 0 0 1 = 2 * p * (1 + e₁ + e₂ - e₃) ∧ h 0 1 1 0 = 2 * p * (1 + e₁ + e₂ - e₃) ∧
    (∀ eJ eK eL : ℂ, (eJ = 0 ∨ eJ = 1) →
      2 * p * (1 - eJ + eK + eL) =
        if eJ = 1 then 2 * p * ((eJ + eK + eL) - 1) else 2 * p * ((eJ + eK + eL) + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ x₃ x₄ hodd
    rw [hh]
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;> fin_cases x₄ <;>
      simp at hodd <;> simp [Fin.sum_univ_two] <;> ring
  rotate_left 8
  · rintro eJ eK eL (rfl | rfl)
    · rw [if_neg zero_ne_one]; ring
    · rw [if_pos rfl]; ring
  all_goals (rw [hh]; simp [Fin.sum_univ_two]; ring)
