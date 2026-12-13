-- Prove2me | solution 3 for BlochQuantumDL.thm1_kumar_patra_half_and_quarter_breakdown
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:52.926688+00:00
-- url     : https://prove2.me/submissions/d86e334b-d649-4df7-aa73-f51819968e80

import Mathlib
import Definitions.hex_08.hex_31.Def_BlochQuantumDistanceLaplacianCore_8BTSYM

open BlochQuantumDL BlochQuantumDL.ZS6 BlochQuantumDL.ZQ6 BlochQuantumDL.ZG
theorem solution (k a n : Int) :
    (3 * (2 * k) = (6 * k - 2) + 2) ∧
    (4 * a = (4 * a - 2) + 2) ∧
    (a ≥ 2 → 3 * a < 2 * (4 * a - 2)) ∧
    (n ≥ 3 → n - 2 < 2 * (n - 1)) := by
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
