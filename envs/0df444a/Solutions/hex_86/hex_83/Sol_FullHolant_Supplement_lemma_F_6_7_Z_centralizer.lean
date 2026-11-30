-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_7_Z_centralizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:11:31.655909+00:00
-- url     : https://prove2.me/submissions/627d1429-a3b4-4a52-b01f-615c7b3fb78f

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Matrix

theorem solution :
    (∀ p q r s l : ℂ, p * s - q * r ≠ 0 →
      !![p, q; r, s] * !![(1 : ℂ), 0; 0, -1] = l • (!![(1 : ℂ), 0; 0, -1] * !![p, q; r, s]) →
      (q = 0 ∧ r = 0 ∧ l = 1) ∨ (p = 0 ∧ s = 0 ∧ l = -1)) ∧
    (∀ a b : ℂ,
      !![a, 0; 0, b] * !![(1 : ℂ), 0; 0, -1] = !![(1 : ℂ), 0; 0, -1] * !![a, 0; 0, b] ∧
      !![0, a; b, 0] * !![(1 : ℂ), 0; 0, -1] = (-1 : ℂ) • (!![(1 : ℂ), 0; 0, -1] * !![0, a; b, 0])) ∧
    (∀ a b μ : ℂ, a ≠ b → !![a, 0; 0, b] * !![a, 0; 0, b] = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) →
      b = -a) ∧
    (∀ a b : ℂ, !![0, a; b, 0] * !![0, a; b, 0] = (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ p q r s l : ℂ, p * s - q * r ≠ 0 →
      (!![p, q; r, s])ᵀ * !![(0 : ℂ), 1; 1, 0] * !![p, q; r, s] = l • !![(0 : ℂ), 1; 1, 0] →
      ((q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0)) ∧ l = p * s + q * r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q r s l hdet h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e10 := congrFun (congrFun h 1) 0
    have e11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
    -- e00 : p = l * p ; e01 : -q = l * q ; e10 : r = -(l * r) ; e11 : -s = -(l * s)
    by_cases hl : l = 1
    · subst hl
      left
      refine ⟨?_, ?_, rfl⟩
      · have : 2 * q = 0 := by linear_combination -e01
        simpa using this
      · have : 2 * r = 0 := by linear_combination e10
        simpa using this
    · have hp : p = 0 := by
        have : (1 - l) * p = 0 := by linear_combination e00
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hl))
      have hs : s = 0 := by
        have : (1 - l) * s = 0 := by linear_combination e11
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hl))
      right
      refine ⟨hp, hs, ?_⟩
      have hqr : q * r ≠ 0 := by
        intro h0; apply hdet; rw [hp, h0]; ring
      have hq : q ≠ 0 := left_ne_zero_of_mul hqr
      have : (1 + l) * q = 0 := by linear_combination -e01
      have := (mul_eq_zero.mp this).resolve_right hq
      linear_combination this
  · intro a b
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro a b μ hab h
    have e00 := congrFun (congrFun h 0) 0
    have e11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e11
    have : (b - a) * (b + a) = 0 := by linear_combination e11 - e00
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have := (mul_eq_zero.mp this).resolve_left hba
    linear_combination this
  · intro a b
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro p q r s l hdet h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
    refine ⟨?_, by linear_combination -e01⟩
    have hpr : p * r = 0 := by linear_combination e00 / 2
    have hqs : q * s = 0 := by linear_combination e11 / 2
    rcases mul_eq_zero.mp hpr with hp | hr
    · right; refine ⟨hp, ?_⟩
      rcases mul_eq_zero.mp hqs with hq | hs
      · exfalso; apply hdet; rw [hp, hq]; ring
      · exact hs
    · left; refine ⟨?_, hr⟩
      rcases mul_eq_zero.mp hqs with hq | hs
      · exact hq
      · exfalso; apply hdet; rw [hr, hs]; ring
