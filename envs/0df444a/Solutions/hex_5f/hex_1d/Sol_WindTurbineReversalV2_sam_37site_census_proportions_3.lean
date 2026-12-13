-- Prove2me | solution 3 for WindTurbineReversalV2.sam_37site_census_proportions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:51.690873+00:00
-- url     : https://prove2.me/submissions/f6c026be-5b2a-49de-91eb-37670b3fdf46

import Mathlib
import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2
theorem solution :
    (37 * 8760 = 324120) ∧
    qLt ⟨493, 10000, by decide⟩ ⟨779, 15788, by decide⟩ ∧
    qLt ⟨779, 15788, by decide⟩ ⟨494, 10000, by decide⟩ ∧
    qLt ⟨783, 1000, by decide⟩ ⟨29, 37, by decide⟩ ∧
    qLt ⟨29, 37, by decide⟩ ⟨784, 1000, by decide⟩ := by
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
