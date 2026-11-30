-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_32_equality_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:58:15.403444+00:00
-- url     : https://prove2.me/submissions/61c05bbb-3e04-4837-bd0c-907a24a4182b

import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem solution (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ b : ℂ, b ≠ 0 ∧
      (!![1, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ) * !![p, 0; 0, q] *
          (!![1, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ).transpose = p • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (!![1, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ).transpose * !![0, 1; 1, 0] *
          (!![1, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ) = b • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (p / q) (by norm_num : 0 < 2)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hb
    exact div_ne_zero hp hq hb.symm
  have hbq : b * b * q = p := by
    rw [← pow_two, hb]; field_simp
  refine ⟨b, hb0, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination hbq
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
