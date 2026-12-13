-- Prove2me | solution 3 for SignedSimplicialBrouwer.fano_k2_cubic_lower_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:40.378316+00:00
-- url     : https://prove2.me/submissions/e845201f-7bf5-46a7-b4d4-e8348b69ce3f

import Mathlib
theorem solution :
    ((649 : Int) * 649 * 649 - 10 * 100 * 649 * 649 + 24 * 10000 * 649 - 8 * 1000000 < 0)
    ∧ ((3 : Int) * 649 * 649 - 20 * 100 * 649 + 24 * 10000 > 0)
    ∧ ((6 : Int) * 649 - 20 * 100 > 0) := by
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
