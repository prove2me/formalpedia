-- Prove2me | solution 2 for YM189.d4_sym_square_monochromatic_obstruction_and_v24_conservation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.054143+00:00
-- url     : https://prove2.me/submissions/9bdaf7b5-ec29-498a-8426-0702eff81bcc

import Mathlib
theorem solution :
    -- Monochromatic 90-deg squares per site (and on L=4 torus with 128 sites):
    (6 + 6 + 6 = 18) ∧
    (128 * 6 = 768) ∧
    (768 + 768 + 768 = 2304) ∧
    -- Per-link neighborhood & weight budgets (cleared by 3 where needed):
    (8 * 2 = 16) ∧
    (6 * 3 = 18) ∧
    (8 * 2 * 2 * 3 + 6 * 3 * 1 = 38 * 3) ∧
    (8 * 2 * 3 + 6 * 1 = 18 * 3) ∧
    -- V_24 vertex-star block (|V|=24, k_cov=2):
    (24 * 8 / 2 = 96) ∧
    (24 * 6 / 2 = 72) ∧
    (96 * 1 * 2 * 3 + 72 * 2 * 1 = 240 * 3) ∧
    (240 = 24 * 10) := by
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
