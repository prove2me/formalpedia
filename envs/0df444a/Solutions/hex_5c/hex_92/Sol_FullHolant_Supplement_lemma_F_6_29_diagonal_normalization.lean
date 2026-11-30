-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_29_diagonal_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:04:03.832265+00:00
-- url     : https://prove2.me/submissions/4c77de31-c6f7-4c68-ab63-2cfc26bdde4b

import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem solution (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 * p = 1 ∧ b ^ 2 * q = 1 ∧
      (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ) * !![p, 0; 0, q] *
          (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ).transpose = 1 ∧
      (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ).transpose * !![0, 1; 1, 0] *
          (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ) = (a * b) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq p⁻¹ (by norm_num : 0 < 2)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq q⁻¹ (by norm_num : 0 < 2)
  have ha2 : a ^ 2 * p = 1 := by rw [ha, inv_mul_cancel₀ hp]
  have hb2 : b ^ 2 * q = 1 := by rw [hb, inv_mul_cancel₀ hq]
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha2
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb2
  refine ⟨a, b, ha0, hb0, ha2, hb2, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination ha2
    · linear_combination hb2
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
