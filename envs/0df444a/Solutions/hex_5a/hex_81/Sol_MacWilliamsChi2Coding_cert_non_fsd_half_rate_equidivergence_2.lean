-- Prove2me | solution 2 for MacWilliamsChi2Coding.cert_non_fsd_half_rate_equidivergence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.97991+00:00
-- url     : https://prove2.me/submissions/bc6bd03f-3c95-4eea-b1ab-8c28c6b5b8d7

import Mathlib
import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q
theorem solution :
    checkDualOrthogonal 2 G_halfRateNonFSD63 G_halfRateNonFSD63_dual = true ∧
    checkDualOrthogonal 2 G_halfRateNonFSD63 G_halfRateNonFSD63 = false ∧
    weightEnumFromGen 2 6 G_halfRateNonFSD63 = [1, 1, 1, 2, 1, 1, 1] ∧
    weightEnumFromGen 2 6 G_halfRateNonFSD63_dual = [1, 0, 4, 0, 3, 0, 0] ∧
    checkMacWilliams 6 3 2 [1, 1, 1, 2, 1, 1, 1] [1, 0, 4, 0, 3, 0, 0] = true ∧
    checkPlessMoments 6 3 2 [1, 1, 1, 2, 1, 1, 1] [1, 0, 4, 0, 3, 0, 0] = true ∧
    checkChi2Parseval 6 3 2 [1, 1, 1, 2, 1, 1, 1] [1, 0, 4, 0, 3, 0, 0] = true := by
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
