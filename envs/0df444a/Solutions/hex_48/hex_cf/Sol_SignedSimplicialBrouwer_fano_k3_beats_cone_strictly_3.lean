-- Prove2me | solution 3 for SignedSimplicialBrouwer.fano_k3_beats_cone_strictly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:37.781254+00:00
-- url     : https://prove2.me/submissions/c11e2f74-ebbc-4589-bc93-e6fb97394b82

import Mathlib
theorem solution :
    17 * 100 > 41 * 41 ∧ 16 * 5 * 100 > 89 * 89 ∧ 70 + 41 + 89 = 200 := by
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
