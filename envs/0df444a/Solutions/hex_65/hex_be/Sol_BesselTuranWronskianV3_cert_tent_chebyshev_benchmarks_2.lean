-- Prove2me | solution 2 for BesselTuranWronskianV3.cert_tent_chebyshev_benchmarks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:00.64057+00:00
-- url     : https://prove2.me/submissions/18fb3ce8-8383-4800-aa91-c8e22a749335

import Mathlib
import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3
theorem solution :
    (tentCoeff 1 2 1 = 1 ∧ 6 * (tentCoeff 1 2 1 * 1) = 1 * 2 * (4 - 1)) ∧
    (tentCoeff 1 3 2 = 2 ∧ 6 * (tentCoeff 1 3 2 * 2) = 1 * 3 * (9 - 1)) ∧
    (tentCoeff 2 5 1 = 2 ∧ tentCoeff 2 5 3 = 6 ∧ tentCoeff 2 5 5 = 3 ∧
      6 * (2 * 1 + 6 * 3 + 3 * 5) = 2 * 5 * (25 - 4)) ∧
    (tentCoeff 3 6 1 = 3 ∧ tentCoeff 3 6 3 = 9 ∧ tentCoeff 3 6 5 = 6 ∧ tentCoeff 3 6 7 = 3 ∧
      6 * (3 * 1 + 9 * 3 + 6 * 5 + 3 * 7) = 3 * 6 * (36 - 9)) := by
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
