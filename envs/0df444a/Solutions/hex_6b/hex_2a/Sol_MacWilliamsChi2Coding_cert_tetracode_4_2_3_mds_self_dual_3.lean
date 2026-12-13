-- Prove2me | solution 3 for MacWilliamsChi2Coding.cert_tetracode_4_2_3_mds_self_dual
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.2114+00:00
-- url     : https://prove2.me/submissions/9bc8957e-db43-4264-a2f9-56ccf07ebe00

import Mathlib
import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q
theorem solution :
    checkDualOrthogonal 3 G_tetracode42 G_tetracode42 = true ∧
    weightEnumFromGen 3 4 G_tetracode42 = [1, 0, 0, 8, 0] ∧
    checkMacWilliams 4 2 3 [1, 0, 0, 8, 0] [1, 0, 0, 8, 0] = true ∧
    checkPlessMoments 4 2 3 [1, 0, 0, 8, 0] [1, 0, 0, 8, 0] = true ∧
    checkChi2Parseval 4 2 3 [1, 0, 0, 8, 0] [1, 0, 0, 8, 0] = true := by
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
