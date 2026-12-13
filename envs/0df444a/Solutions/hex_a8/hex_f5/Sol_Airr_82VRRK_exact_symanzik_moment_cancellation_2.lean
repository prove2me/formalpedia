-- Prove2me | solution 2 for Airr_82VRRK.exact_symanzik_moment_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.387183+00:00
-- url     : https://prove2.me/submissions/dfc444aa-6bfc-4939-9f36-598103a27301

import Mathlib
theorem solution :
    -- PosWeight_BT: (1/2)*2 + (1/6)*6 = 2  (x6: 3*2 + 1*6 = 12 = 6*2)
    (3 * 2 + 1 * 6 = 6 * 2) ∧
    -- Sym_Square: 2*2 - (1/3)*6 = 2 (x3: 6*2 = 3*2 + 6) and 2*(-1/9) - (1/3)*(-2/3) = 0 (x9: 2*1 = 1*2)
    (6 * 2 = 3 * 2 + 6 ∧ 2 * 1 = 1 * 2) ∧
    -- Sym_Rhombus: 2*2 - (1/6)*12 = 2 (x6: 12*2 = 6*2 + 12) and 2*(-1/9) - (1/6)*(-4/3) = 0 (x18: 4*1 = 1*4)
    (12 * 2 = 6 * 2 + 12 ∧ 4 * 1 = 1 * 4) ∧
    -- Exact s4/s2 ratios: Tri = BT (1/18), Sq = Rh (1/9 = 2/18), Chair (1/12 = 3/36)
    (1 * 6 = 3 * 2 ∧ 2 * 12 = 4 * 6 ∧ 2 * 18 = 3 * 12) := by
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
