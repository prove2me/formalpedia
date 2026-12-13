-- Prove2me | solution 2 for YM197.thm5_uniform_allN_c0_threshold_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.380077+00:00
-- url     : https://prove2.me/submissions/d498f31d-c3f8-4109-8379-b0b31d0b291e

import Mathlib
theorem solution :
    (2688 < 2700) /\
    (2700 < 2765) /\
    (2765 < 2800) /\
    (2800 < 2842) /\
    (2842 < 2871) /\
    (2871 < 2900) /\
    (2900 < 2909) /\
    (2909 < 2957) /\
    (2957 < 2977) /\
    (2977 < 3000) /\
    (3000 < 3013) := by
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
