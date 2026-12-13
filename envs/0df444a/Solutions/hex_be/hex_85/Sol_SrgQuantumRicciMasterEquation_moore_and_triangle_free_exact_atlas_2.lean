-- Prove2me | solution 2 for SrgQuantumRicciMasterEquation.moore_and_triangle_free_exact_atlas
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.961164+00:00
-- url     : https://prove2.me/submissions/ceed1751-5543-4c88-8be5-cfe73dc90072

import Mathlib
theorem solution :
    -- mu = 1: 4*kappa = 4 - 2k
    (4 - 2 * 2 = 0 ∧ 4 - 2 * 3 = -2 ∧ 4 - 2 * 7 = -10 ∧ 4 - 2 * 57 = -110) ∧
    -- mu >= 2: parabola margin (2k*mu - 4k + 4*mu)*v - 4*mu > 0 for Clebsch, Gewirtz, M22, Higman-Sims
    ((2 * 5 * 2 - 4 * 5 + 4 * 2) * 16 > 4 * 2 ∧
     (2 * 10 * 2 - 4 * 10 + 4 * 2) * 56 > 4 * 2 ∧
     (2 * 16 * 4 - 4 * 16 + 4 * 4) * 77 > 4 * 4 ∧
     (2 * 22 * 6 - 4 * 22 + 4 * 6) * 100 > 4 * 6) := by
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
