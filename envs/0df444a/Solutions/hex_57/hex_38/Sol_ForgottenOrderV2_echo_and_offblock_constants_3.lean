-- Prove2me | solution 3 for ForgottenOrderV2.echo_and_offblock_constants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:11.865486+00:00
-- url     : https://prove2.me/submissions/5eb9fc1f-5ff1-4c6f-b639-65964f539cf5

import Mathlib
import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2
theorem solution :
    -- Theorem 7.2: (4^6) / (720 * 4^(3/2)) = 4096 / (720 * 8) = 32 / 45
    4096 * 45 = 32 * (720 * 8) ∧
    -- Theorem 8.1 multinomial constants:
    -- C(4,2) * 4^4 / 24 = 64, C(4,1) * 4^4 / 24 = 128/3, 4^4 / 24 = 32/3
    6 * 256 = 64 * 24 ∧
    (4 * 256) * 3 = 128 * 24 ∧
    256 * 3 = 32 * 24 := by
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
