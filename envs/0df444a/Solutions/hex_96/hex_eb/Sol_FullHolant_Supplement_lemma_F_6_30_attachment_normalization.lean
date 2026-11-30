-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_30_attachment_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:44.82314+00:00
-- url     : https://prove2.me/submissions/ba7e8655-515f-4822-a588-3455e0332f9b

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem solution :
    (∀ (κ s : ℂ),
      (κ • (!![1, 0; 0, s] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, (-1)]) *
          ((2 : ℂ) • !![1, 0; 0, (-1)]) =
        (2 * κ) • (!![1, 0; 0, s] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ (qt : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) (r₁ r₂ r₃ r₄ : ℂ) (y₁ y₂ y₃ y₄ : Fin 2),
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, qt a b c d *
          (!![1, 0; 0, r₁] : Matrix (Fin 2) (Fin 2) ℂ) a y₁ *
          (!![1, 0; 0, r₂] : Matrix (Fin 2) (Fin 2) ℂ) b y₂ *
          (!![1, 0; 0, r₃] : Matrix (Fin 2) (Fin 2) ℂ) c y₃ *
          (!![1, 0; 0, r₄] : Matrix (Fin 2) (Fin 2) ℂ) d y₄ =
        qt y₁ y₂ y₃ y₄ * (r₁ ^ y₁.val * r₂ ^ y₂.val * r₃ ^ y₃.val * r₄ ^ y₄.val)) := by
  refine ⟨?_, ?_⟩
  · intro κ s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro qt r₁ r₂ r₃ r₄ y₁ y₂ y₃ y₄
    fin_cases y₁ <;> fin_cases y₂ <;> fin_cases y₃ <;> fin_cases y₄ <;>
      simp [Fin.sum_univ_two] <;> ring
