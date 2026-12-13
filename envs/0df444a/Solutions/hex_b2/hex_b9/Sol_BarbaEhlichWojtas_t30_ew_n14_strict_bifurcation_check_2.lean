-- Prove2me | solution 2 for BarbaEhlichWojtas.t30_ew_n14_strict_bifurcation_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:27.790955+00:00
-- url     : https://prove2.me/submissions/90da831f-317a-48d9-bfdf-4b9b9bbc0e48

import Mathlib
import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr
theorem solution :
    -- ||Q_14||_1 = 24 sqrt(3) + 2 sqrt(26) > 14 * sqrt(13) = ||C_14 / sqrt(13)||_1
    -- Square both sides: (24sqrt(3)+2sqrt(26))^2 = 1728 + 104 + 96 sqrt(78) = 1832 + 96 sqrt(78) vs 196*13 = 2548
    -- <=> 96 sqrt(78) > 716 <=> 9216 * 78 = 718848 > 512656 = 716^2!
    (96 : Int) * 96 * 78 > 716 * 716 ∧ (1728 : Int) + 104 = 1832 ∧ (2548 : Int) - 1832 = 716 := by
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
