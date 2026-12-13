-- Prove2me | solution 3 for BkmEntropicCurvature.thm29_tau1_qutrit_rational_denominators
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:13.505423+00:00
-- url     : https://prove2.me/submissions/4d00d505-2885-4944-b7cd-f48ebc032c99

import Mathlib
theorem solution :
    (1 + 1 * 1 = (2 : Int)) /\ (1 + 4 * 4 = (17 : Int)) /\ (1 + 5 * 5 = (26 : Int)) /\
    (3 * (3 - 1) = (6 : Int)) := by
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
