-- Prove2me | solution 2 for YM207.thm4_net_bundling_dichotomy_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:06.330571+00:00
-- url     : https://prove2.me/submissions/56baf528-70d4-43c6-bf3d-711f44694680

import Mathlib
theorem solution :
    (372856 + 44265 = 417121) ∧
    (600531 + 91827 = 692358) ∧
    (541950 + 106254 = 648204) ∧
    (399444 + 97205 = 496649) := by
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
