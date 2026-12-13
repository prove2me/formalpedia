-- Prove2me | solution 2 for YM206.thm2_60deg_plane_isotropy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.655902+00:00
-- url     : https://prove2.me/submissions/c2efbb31-bc6c-40a4-a7df-9e8c021e0de0

import Mathlib
theorem solution :
    -- Tri: 4 * (1/576) = 5 * (1/720)  <=> 4 * 720 = 5 * 576
    (4 * 720 = 5 * 576) ∧
    -- Rhombus: 4 * (13/288) = 5 * (13/360) <=> 4 * 13 * 360 = 5 * 13 * 288
    (4 * 13 * 360 = 5 * 13 * 288) ∧
    -- 2x2_Tri: 4 * (4/9) = 5 * (16/45) <=> 4 * 4 * 45 = 5 * 16 * 9
    (4 * 4 * 45 = 5 * 16 * 9) ∧
    -- Hexagon: 4 * (209/288) = 5 * (209/360) <=> 4 * 209 * 360 = 5 * 209 * 288
    (4 * 209 * 360 = 5 * 209 * 288) ∧
    -- Planar_Square_90 breaks 5/4 with exact positive defect 4320:
    -- 4 * (5/288) = 14400 / (288*720) < 18720 / (288*720) = 5 * (13/720)
    (4 * 5 * 720 + 4320 = 5 * 13 * 288) := by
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
