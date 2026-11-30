-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_4_19_walsh_matrices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:54:17.95013+00:00
-- url     : https://prove2.me/submissions/3b5d2db9-c282-4b55-bbd3-c82888853438

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Matrix Complex

theorem solution :
    (∀ l r : ℂ,
      !![(1 : ℂ) / 2, 1 / 2; 1 / 2, -1 / 2] *
        (!![(1 : ℂ), 1; 1, -1] * !![2 * l, 0; 0, -(2 * l * r)] * !![(1 : ℂ), 1; 1, -1]ᵀ *
          !![(0 : ℂ), 1; 1, 0]) * !![(1 : ℂ), 1; 1, -1] = !![4 * l, 0; 0, 4 * l * r]) ∧
    (∀ (r : ℂ) (ℓ : ℕ), 1 ≤ ℓ → r ^ ℓ = 1 →
      !![(1 : ℂ), 0; 0, r] ^ (ℓ - 1) = !![(1 : ℂ), 0; 0, r⁻¹]) ∧
    (∀ c : ℂ, c * c = 1 / 2 →
      (c • !![(1 : ℂ), -I; 1, I]) * (c • !![(1 : ℂ), 1; I, -I]) = 1 ∧
      (c • !![(1 : ℂ), -I; 1, I])ᵀ * !![(0 : ℂ), 1; 1, 0] * (c • !![(1 : ℂ), -I; 1, I]) = 1) ∧
    (∀ (c : ℂ) (w : ℕ), c * (1 + (-1) ^ w) = if Even w then 2 * c else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l r
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring
  · intro r ℓ hℓ hr
    have hdiag : ∀ n : ℕ, !![(1 : ℂ), 0; 0, r] ^ n = !![(1 : ℂ), 0; 0, r ^ n] := by
      intro n
      induction n with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
      | succ n ih =>
        rw [pow_succ, ih]; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    rw [hdiag]
    have hr0 : r ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at hr; exact zero_ne_one hr
    have : r ^ (ℓ - 1) = r⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel hℓ, hr]
    rw [this]
  · intro c hc
    have hII : I * I = -1 := I_mul_I
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
          | linear_combination 2 * hc - (c * c) * hII
          | linear_combination (-(c * c)) * hII
          | linear_combination (c * c) * hII
          | linear_combination 2 * hc
          | linear_combination (-2 * c * c) * hII + 2 * hc
          | linear_combination (2 * c * c) * hII
          | linear_combination (-2 * c * c) * hII
          | linear_combination 2 * hc - (2 * c * c) * hII
          | linear_combination 2 * hc + (2 * c * c) * hII
          | linear_combination hc - (c * c) * hII
          | linear_combination hc + (c * c) * hII
          | ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
          | linear_combination 2 * hc - (c * c) * hII
          | linear_combination (-(c * c)) * hII
          | linear_combination (c * c) * hII
          | linear_combination 2 * hc
          | linear_combination (-2 * c * c) * hII + 2 * hc
          | linear_combination (2 * c * c) * hII
          | linear_combination (-2 * c * c) * hII
          | linear_combination 2 * hc - (2 * c * c) * hII
          | linear_combination 2 * hc + (2 * c * c) * hII
          | linear_combination hc - (c * c) * hII
          | linear_combination hc + (c * c) * hII
          | ring
  · intro c w
    rcases Nat.even_or_odd w with h | h
    · rw [h.neg_one_pow, if_pos h]; ring
    · rw [h.neg_one_pow, if_neg (Nat.not_even_iff_odd.mpr h)]; ring
