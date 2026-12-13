-- Prove2me | solution 2 for Airr_8CA8N6.ym231_hofstadter_exact_algebraic_edges
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.149759+00:00
-- url     : https://prove2.me/submissions/29aeaf61-3911-4fb8-a845-b2f1e560fa73

import Mathlib
theorem solution :
    -- Z^4 M = 6 (B = 2*pi/3): lam_FP = 3 - sqrt(3) in (1.26794, 1.26795)
    -- <=> (3 - 1.26794)^2 > 3 and (3 - 1.26795)^2 < 3
    ((300000 - 126794) * (300000 - 126794) > 3 * 100000 * 100000) ∧
    ((300000 - 126795) * (300000 - 126795) < 3 * 100000 * 100000) ∧
    -- Z^4 M = 8 (B = pi/2): lam_FP = 4 - 2*sqrt(2) in (1.17157, 1.17158)
    -- <=> (4 - 1.17157)^2 > 8 and (4 - 1.17158)^2 < 8
    ((400000 - 117157) * (400000 - 117157) > 8 * 100000 * 100000) ∧
    ((400000 - 117158) * (400000 - 117158) < 8 * 100000 * 100000) := by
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
