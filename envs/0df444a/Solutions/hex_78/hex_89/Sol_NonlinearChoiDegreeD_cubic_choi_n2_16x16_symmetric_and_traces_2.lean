-- Prove2me | solution 2 for NonlinearChoiDegreeD.cubic_choi_n2_16x16_symmetric_and_traces
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:29.691046+00:00
-- url     : https://prove2.me/submissions/a42e670f-843c-4800-ae06-0c5b9c9234c8

import Mathlib
import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD
theorem solution :
    let M2 := mat16Mul cubicC3N2 cubicC3N2
    let M3 := mat16Mul M2 cubicC3N2
    (∀ r c : Fin 16, cubicC3N2 r c = cubicC3N2 c r) ∧
    mat16Tr cubicC3N2 = 12 ∧
    mat16Tr M2 = 216 ∧
    mat16Tr M3 = 1476 := by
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
