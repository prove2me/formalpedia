-- Prove2me | solution 2 for BbcgCgwwSurgeryCerts.cert_thm2_antipodal_lsi_phase_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.619371+00:00
-- url     : https://prove2.me/submissions/db3a2e50-93b5-4cd3-82ed-596d0e306d3a

import Mathlib
theorem solution :
    -- (1) K_4 tetrahedral symmetry sum: T_path (3+3+6+6=18) = T_star (3+3+3+9=18), ratio 4/18 = 2/9
    (3 + 3 + 6 + 6 = 18) ∧
    (3 + 3 + 3 + 9 = 18) ∧
    (4 * 9 = 2 * 18) ∧
    -- (2) Monotone ordering of antipodal LSI lower bounds: 8/63 < 6/35 < 2/9 < 4/15 < 1/3
    (Nat.blt (8 * 35) (6 * 63) = true) ∧
    (Nat.blt (6 * 9) (2 * 35) = true) ∧
    (Nat.blt (2 * 15) (4 * 9) = true) ∧
    (Nat.blt (4 * 3) (1 * 15) = true) ∧
    -- (3) SU(2k) formula N/(N^2-1) exact denominators for N=2,4,6,8: 3, 15, 35, 63
    (2 * 2 - 1 = 3) ∧ (4 * 4 - 1 = 15) ∧ (6 * 6 - 1 = 35) ∧ (8 * 8 - 1 = 63) := by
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
