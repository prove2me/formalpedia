-- Prove2me | solution 2 for K4BgFieldLFQ4Certs.cert_thm3_q4_axial_propagator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:44.426748+00:00
-- url     : https://prove2.me/submissions/231dbe92-b481-4834-a467-1b99b89a6548

import Mathlib
theorem solution :
    (1024 * 81 = 82944) ∧
    (11 + 6 + 0 + 7 = 24) ∧
    (0 + 2 * 7 = 3 + 11) ∧
    (Nat.blt (3 * 6) (5 * 4) = true) ∧
    (Nat.blt (5 * 204) (179 * 6) = true) ∧
    (Nat.blt (17 * 2) (3 * 24) = true) := by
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
