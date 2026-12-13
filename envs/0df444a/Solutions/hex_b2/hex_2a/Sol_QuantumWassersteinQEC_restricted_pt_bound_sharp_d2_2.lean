-- Prove2me | solution 2 for QuantumWassersteinQEC.restricted_pt_bound_sharp_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:21.075092+00:00
-- url     : https://prove2.me/submissions/cfef6846-bb9f-41b8-ba21-82e7170f50ed

import Mathlib
import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt
theorem solution (d : Int) (hd : 2 ≤ d) :
    1 ≤ d - 1 ∧ d - 1 < d ∧ (2 - 1 : Int) = 1 ∧ (3 ≤ d → d < 2 * (d - 1)) := by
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
