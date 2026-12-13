-- Prove2me | solution 2 for YM206.thm1_pure_34link_oa4_nogo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.165345+00:00
-- url     : https://prove2.me/submissions/a140501c-7ca5-4625-955d-8e740074dd14

import Mathlib
theorem solution :
    -- Tri: c0 = 1, c2 = -1/18, c4_ax = 1/720
    (7 * 720 * 1 + 2160 * 1 = 180 * 40) ∧
    -- Planar_Square_90: c0 = 3, c2 = -1/3, c4_ax = 13/720
    (7 * 720 * 3 + 2160 * 13 = 180 * 240) ∧
    -- Planar_Rhombus_60_120: c0 = 6, c2 = -2/3, c4_ax = 13/360 = 26/720
    (7 * 720 * 6 + 2160 * 26 = 180 * 480) ∧
    -- Bent_Tetra_Cycle_2_2: c0 = 3, c2 = -1/6, c4_ax = 1/240 = 3/720
    (7 * 720 * 3 + 2160 * 3 = 180 * 120) ∧
    -- Bent_Chair_2_4: c0 = 12, c2 = -1, c4_ax = 2/45 = 32/720
    (7 * 720 * 12 + 2160 * 32 = 180 * 720) := by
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
