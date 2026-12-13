-- Prove2me | solution 2 for NonlinearChoiAndo.pauli3_tr_x2_not_3_positive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:19.3607+00:00
-- url     : https://prove2.me/submissions/a3663ac4-5581-40e1-b5b4-cbabfee9a64c

import Mathlib
import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo
theorem solution :
    let b11 := pauliPairTrSq pI pI
    let b12 := pauliPairTrSq pI pJ
    let b13 := pauliPairTrSq pI pZ
    let b22 := pauliPairTrSq pJ pJ
    let b23 := pauliPairTrSq pJ pZ
    let b33 := pauliPairTrSq pZ pZ
    b11 = 2 ∧ b12 = -2 ∧ b13 = 2 ∧ b22 = 2 ∧ b23 = 2 ∧ b33 = 2 ∧
    b11 + b22 + b33 + 2 * b12 - 2 * b13 - 2 * b23 = -6 ∧
    b11 + b12 - b13 = -2 ∧
    b12 + b22 - b23 = -2 ∧
    b13 + b23 - b33 = 2 ∧
    b11 * (b22 * b33 - b23 * b23) - b12 * (b12 * b33 - b23 * b13) + b13 * (b12 * b23 - b22 * b13) = -32 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
