-- Prove2me | solution 3 for QuantumCRNT.T36_ring_speedup_threshold_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:14.651736+00:00
-- url     : https://prove2.me/submissions/e0b39f60-2dcf-4f77-b3d8-bed45fc1d72f

import Mathlib
theorem solution :
    -- 16/35 * (135/100)^2 = 16 * 18225 / (35 * 10000) = 291600 / 350000 < 1!
    (16 * 135 * 135 : Int) < 35 * 100 * 100 := by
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
