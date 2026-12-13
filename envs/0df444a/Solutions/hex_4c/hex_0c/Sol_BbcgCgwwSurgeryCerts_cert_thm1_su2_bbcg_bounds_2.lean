-- Prove2me | solution 2 for BbcgCgwwSurgeryCerts.cert_thm1_su2_bbcg_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.600023+00:00
-- url     : https://prove2.me/submissions/e0c15c77-306f-48ac-a5f5-f4dc9d8c2da9

import Mathlib
theorem solution :
    -- (1) Asymptotic BBCG factor 1/3 + 2 = 7/3 (scaled by 3: 1 + 6 = 7)
    (1 + 2 * 3 = 7) ∧
    -- (2) Finite-beta exact rational BBCG bounds beta * C_P:
    --     beta=10 (c=1/2): 2/3 + 20/6 = 4 (scaled by 6: 4 + 20 = 24 = 4*6)
    (4 + 20 = 4 * 6) ∧
    --     beta=50 (c=7/10): 10/21 + 100/42 = 20/7 (scaled by 42: 20 + 100 = 120 = 20*6)
    (20 + 100 = 20 * 6) ∧
    --     beta=100 (c=4/5): 5/12 + 200/87 = 315/116 (scaled by 1044: 435 + 2400 = 2835 = 315*9)
    (5 * 87 + 200 * 12 = 315 * 9) ∧
    --     beta=500 (c=9/10): 10/27 + 1000/472 = 3965/1593 (scaled by 12744: 4720 + 27000 = 31720 = 3965*8)
    (10 * 472 + 1000 * 27 = 3965 * 8) ∧
    -- (3) Strict monotone approach to 7/3: 3965/1593 < 315/116 < 20/7 < 4 and 7/3 < 3965/1593
    (Nat.blt (7 * 1593) (3965 * 3) = true) ∧
    (Nat.blt (3965 * 116) (315 * 1593) = true) ∧
    (Nat.blt (315 * 7) (20 * 116) = true) := by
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
