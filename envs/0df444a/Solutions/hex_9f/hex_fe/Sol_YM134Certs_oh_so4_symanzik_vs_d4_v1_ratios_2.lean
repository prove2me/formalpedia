-- Prove2me | solution 2 for YM134Certs.oh_so4_symanzik_vs_d4_v1_ratios
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:30.215483+00:00
-- url     : https://prove2.me/submissions/eff4fe59-475f-456e-af77-df908908357f

import Mathlib
theorem solution :
    (25 * 1792 + 16 * 40 == 71 * 16 * 40) = true ∧
    (350 + 45 == 5 * 79) = true ∧
    (71 * 64 == 4544) = true ∧
    (1440 * 2 == 192 * 15) = true := by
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
