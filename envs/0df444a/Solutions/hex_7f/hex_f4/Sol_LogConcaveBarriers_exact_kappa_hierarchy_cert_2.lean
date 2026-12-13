-- Prove2me | solution 2 for LogConcaveBarriers.exact_kappa_hierarchy_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.97322+00:00
-- url     : https://prove2.me/submissions/b888e600-8e45-4f9b-8a07-bc7af74bb33e

import Mathlib
theorem solution :
    (14142 * 14142 < 2 * 10000 * 10000 ∧ 2 * 10000 * 10000 < 14143 * 14143) ∧
    (22360 * 22360 < 5 * 10000 * 10000 ∧ 5 * 10000 * 10000 < 22361 * 22361) ∧
    (5000 * 3 < 130000 - 8 * 14143) ∧                                     -- 0.5 < M(1/2)
    ((130000 - 8 * 14142) * 4 < 3 * (10000 + 2 * 6931)) ∧                 -- M(1/2) < M(0)
    ((10000 + 2 * 6932) * 2 < 4 * (22360 - 10000)) ∧                      -- M(0) < (sqrt(5)-1)/2
    ((22361 - 10000) * 2718 < 2 * 10000 * (2718 - 1000)) ∧                -- (sqrt(5)-1)/2 < 1 - 1/e
    (10000 * (2719 - 1000) * 8 < 2719 * (40000 + 10986)) ∧                -- 1 - 1/e < M(-1)
    (40000 + 10987 < 60000) := by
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
