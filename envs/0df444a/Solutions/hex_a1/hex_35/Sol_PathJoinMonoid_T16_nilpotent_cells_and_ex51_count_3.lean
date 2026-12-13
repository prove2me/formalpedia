-- Prove2me | solution 3 for PathJoinMonoid.T16_nilpotent_cells_and_ex51_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:06.596667+00:00
-- url     : https://prove2.me/submissions/ecff5bb7-d155-4da5-8015-ada1eea2c3fc

import Mathlib
import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid
theorem solution :
    mul ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    mul ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    mul ⟨0, 0, -1, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    2 * 2025 = 4050 := by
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
