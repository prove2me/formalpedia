-- Prove2me | solution 3 for BarbaEhlichWojtas.t32_conference_vs_grover_l4_ordering
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:39.405608+00:00
-- url     : https://prove2.me/submissions/a0bb0044-6509-4a9e-8d00-39372faf6baa

import Mathlib
import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr
theorem solution :
    -- Exact ordering across small dimensions: 1 (H_4) < 57/50 (O_15^*) < 29/25 (G_5) < 6/5 (C_6) < 11/9 (G_3)
    (50 : Int) < 57 ∧
    (57 : Int) * 25 < 29 * 50 ∧
    (29 : Int) * 5 < 6 * 25 ∧
    (6 : Int) * 9 < 11 * 5 := by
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
