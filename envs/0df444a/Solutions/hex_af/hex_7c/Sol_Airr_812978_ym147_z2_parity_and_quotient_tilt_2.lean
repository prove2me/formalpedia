-- Prove2me | solution 2 for Airr_812978.ym147_z2_parity_and_quotient_tilt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.920085+00:00
-- url     : https://prove2.me/submissions/4b962d0a-9acf-4e72-81d8-a324ddcdecd8

import Mathlib
theorem solution :
    -- Even-N gradient shift 1/(4 N^3) at N = 4 (256), N = 6 (864), vs SU(2) pseudoreal 1/16
    -- Quotient-tilt q(1/4) = 40/9, q(1/2) = 8, margin m(1/2) = 3/2
    Nat.beq (4 * 4 * 4 * 4) 256 = true ∧
    Nat.beq (4 * 6 * 6 * 6) 864 = true ∧
    Nat.beq (4 * 2 * 2) 16 = true ∧
    Nat.beq ((3 * 4 - 2) * 4) 40 = true ∧
    Nat.beq ((4 - 1) * (4 - 1)) 9 = true ∧
    Nat.beq ((3 * 2 - 2) * 2) 8 = true := by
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
