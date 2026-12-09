-- Prove2me | solution 1 for BoundInfo.eq_D_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:18:55.516009+00:00
-- url     : https://prove2.me/submissions/03f8f452-999e-450b-bf7c-6a3edeb92f39

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical Matrix

open BoundInfo in
theorem solution :
    sourceJ = withEve tableIMarginal eveChannelJ ∧
    matA = (1 / 18 : ℝ) • vecMulVec ![2, 1] ![2, 1] ∧
    matB = (1 / 18 : ℝ) • vecMulVec ![1, 2] ![1, 2] ∧
    CondIndep sourceJ ∧ condMutualInfo sourceJ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext p
    obtain ⟨x, y, j⟩ := p
    fin_cases x <;> fin_cases y <;> fin_cases j <;>
      simp [sourceJ, withEve, tableIMarginal, eveChannelJ, compose, latentChannel, bsc, matA, matB,
        Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matA, vecMulVec] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matB, vecMulVec] <;> norm_num
  · intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [sourceJ, matA, matB, Fin.sum_univ_two] <;> norm_num
  · simp only [condMutualInfo, entropy, Fintype.sum_prod_type, Fin.sum_univ_two, sourceJ, matA, matB]
    simp
    norm_num
    have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have l9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    have l18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
      rw [show (18:ℝ) = 2 * 9 by norm_num, Real.log_mul (by norm_num) (by norm_num), l9]
    have a3 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
    have a6 : Real.log (1 / 6) = -(Real.log 2 + Real.log 3) := by rw [one_div, Real.log_inv, l6]
    have a2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have a9 : Real.log (1 / 9) = -(2 * Real.log 3) := by rw [one_div, Real.log_inv, l9]
    have a18 : Real.log (1 / 18) = -(Real.log 2 + 2 * Real.log 3) := by
      rw [one_div, Real.log_inv, l18]
    have a29 : Real.log (2 / 9) = Real.log 2 - 2 * Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), l9]
    have h2 : Real.log 2 ≠ 0 := by positivity
    simp only [Real.negMulLog, a3, a6, a2, a9, a18, a29]
    field_simp
    ring
