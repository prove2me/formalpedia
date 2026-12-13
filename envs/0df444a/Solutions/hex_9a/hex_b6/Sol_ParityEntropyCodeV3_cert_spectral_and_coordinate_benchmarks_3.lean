-- Prove2me | solution 3 for ParityEntropyCodeV3.cert_spectral_and_coordinate_benchmarks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:36.88049+00:00
-- url     : https://prove2.me/submissions/2e4f171e-7d24-46ce-b906-10e23d37dd3f

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3
theorem solution :
    ((3 : Int) * 2 < 4 * 2 ∧ 4 * 2 < 3 * 4) ∧
    ((3 - 1) * (3 - 1) > 3 ∧ (6 - 3) * (6 - 3) < 3 * 4) ∧
    ((3 : Int) ^ 7 > 2 ^ 4 * 2 ^ 7) := by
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
