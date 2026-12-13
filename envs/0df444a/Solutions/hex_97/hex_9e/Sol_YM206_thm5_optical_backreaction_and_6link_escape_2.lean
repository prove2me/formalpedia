-- Prove2me | solution 2 for YM206.thm5_optical_backreaction_and_6link_escape
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.193503+00:00
-- url     : https://prove2.me/submissions/41e1f1c7-6808-423a-9fe4-6d35e4800615

import Mathlib
theorem solution :
    -- Sum of c0 across all 9 orbits equals sum of h_opt3 across all 9 orbits (= 131)
    (1 + 3 + 6 + 3 + 12 + 18 + 16 + 48 + 24 = 131) ∧
    -- 2x2_Tri breaks the 3+4-link No-Go with exact residual 240/7 (x 5040 = 172800)
    (7 * 720 * 16 + 2160 * 256 = 180 * 2560 + 240 * 720) ∧
    -- Hexagon breaks the 3+4-link No-Go with exact residual 480/7 (x 5040 = 345600)
    (7 * 720 * 18 + 2160 * 418 = 180 * 3600 + 480 * 720) ∧
    -- Total loops per site of minimal 3-orbit D4_Sym_Oa4: 32 + 48 + 32 = 112
    (32 + 48 + 32 = 112) := by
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
