-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_3_3_eo_completion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:12.318711+00:00
-- url     : https://prove2.me/submissions/5c954a23-0c22-48c8-87be-bd73570deddd

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Matrix Complex

theorem solution :
    (∀ c : ℂ, c * c = 1 / 2 →
      (c • !![(1 : ℂ), 1; I, -I])ᵀ * (c • !![(1 : ℂ), 1; I, -I]) = !![0, 1; 1, 0]) ∧
    (∀ K U M : Matrix (Fin 2) (Fin 2) ℂ, Kᵀ * K = !![0, 1; 1, 0] → K * U = M →
      Uᵀ * !![0, 1; 1, 0] * U = Mᵀ * M) ∧
    (∀ (k d : ℕ) (x : Fin k → Bool), (∑ i, (x i).toNat) = d → k ≤ 2 * d →
      2 * (∑ i, (Fin.append x (fun _ : Fin (2 * d - k) => false) i).toNat) = k + (2 * d - k)) ∧
    (∀ (k d : ℕ) (x : Fin k → Bool), (∑ i, (x i).toNat) = d → 2 * d < k →
      2 * (∑ i, (Fin.append x (fun _ : Fin (k - 2 * d) => true) i).toNat) = k + (k - 2 * d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
        | linear_combination (c * c) * I_mul_I
        | linear_combination 2 * hc - (c * c) * I_mul_I
  · intro K U M hK hM
    rw [← hM, Matrix.transpose_mul, ← hK]; simp only [Matrix.mul_assoc]
  · intro k d x hx hk
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Bool.toNat_false, Finset.sum_const_zero,
      add_zero, hx]
    omega
  · intro k d x hx hk
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Bool.toNat_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hx]
    omega
