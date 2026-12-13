-- Prove2me | solution 2 for QuantumEntanglementCatalysis.jonathan_plenio_exact_qubit_window
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.57223+00:00
-- url     : https://prove2.me/submissions/ad8761c3-56b8-49b4-9272-8156141dbc39

import Mathlib
theorem solution :
    -- Endpoint x = 2/3 (c = (3, 2)/5, scale by 500):
    -- p x c = (120, 120, 80, 80, 30, 30, 20, 20)
    -- q x c = (150, 100, 75, 75, 50, 50, 0, 0)
    (120 ≤ 150) ∧ (240 ≤ 250) ∧ (320 ≤ 325) ∧ (400 ≤ 400) ∧
    (430 ≤ 450) ∧ (460 ≤ 500) ∧ (480 ≤ 500) ∧
    -- Strict window width 3/5 < 2/3:
    3 * 3 < 2 * 5 ∧
    -- Endpoint x = 3/5 (c = (5, 3)/8, scale by 800):
    -- p x c = (200, 200, 120, 120, 50, 50, 30, 30)
    -- q x c = (250, 150, 125, 125, 75, 75, 0, 0)
    (200 ≤ 250) ∧ (400 ≤ 400) ∧ (520 ≤ 525) ∧ (640 ≤ 650) ∧
    (690 ≤ 725) ∧ (740 ≤ 800) ∧ (770 ≤ 800) := by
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
