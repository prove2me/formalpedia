-- Prove2me | solution 1 for Cao2026.lemma21_order
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T18:07:18.934531+00:00
-- url     : https://prove2.me/submissions/82ce0adc-90f7-4161-ac7e-ee04fa3b05e1

import Definitions.hex_72.hex_06.Def_Cao2026_Defs

open Cao2026

theorem solution :
    Λ4 1 < 1 ∧ 1 / 2 < Λ4 1 ∧ Λ4 2 = 1 / 2 ∧ Λ4 3 < 0 ∧ -1 < Λ4 3 := by
  have h169 : Real.sqrt (169 : ℝ) = 13 := by
    rw [show (169 : ℝ) = 13 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h289 : Real.sqrt (289 : ℝ) = 17 := by
    rw [show (289 : ℝ) = 17 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h13 : (13 : ℝ) < Real.sqrt 209 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 169) (by norm_num : (169 : ℝ) < 209)
    rw [h169] at h
    exact h
  have h17 : Real.sqrt 209 < (17 : ℝ) := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 209) (by norm_num : (209 : ℝ) < 289)
    rw [h289] at h
    exact h
  have hnn : (0 : ℝ) ≤ Real.sqrt 209 := Real.sqrt_nonneg 209
  simp only [Λ4, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  refine ⟨by linarith, by linarith, by norm_num, by linarith, by linarith⟩
