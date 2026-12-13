-- Prove2me | solution 2 for Airr_9DVAC2.d4_24cell_gribov_radius_exact_floor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.76488+00:00
-- url     : https://prove2.me/submissions/606b8ffa-85a2-4275-aae9-bc0cabd43919

import Mathlib
theorem solution :
    -- 65 < (9 - 4*(484/1000)^2)^2  <=>  65 * 1000^4 < (9 * 1000^2 - 4 * 484^2)^2
    (65 * (1000 ^ 4) < (9 * (1000 ^ 2) - 4 * (484 ^ 2)) ^ 2) ∧
    -- And upper bound sqrt(u*) < 485/1000 <=> (9 * 1000^2 - 4 * 485^2)^2 < 65 * 1000^4
    ((9 * (1000 ^ 2) - 4 * (485 ^ 2)) ^ 2 < 65 * (1000 ^ 4)) := by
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
