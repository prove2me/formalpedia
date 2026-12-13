-- Prove2me | solution 2 for QuaternionicChiralZeno.thm26_kn_all_to_all_exact_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:11.889839+00:00
-- url     : https://prove2.me/submissions/87ce0232-cfa5-4095-8424-ebf1a16d69b8

import Mathlib
import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat
theorem solution :
    -- Cleared-denominator checks: (N+2)^2 - N^4 = 2*N*(N+2) * (num/den)
    let f (N : Int) : Int := (N + 2) * (N + 2) - N * N * N * N
    (f 2 = 0) ∧
    (f 3 * 15 = 2 * 3 * 5 * (-28)) ∧
    (f 4 * 12 = 2 * 4 * 6 * (-55)) ∧
    (f 5 * 35 = 2 * 5 * 7 * (-288)) ∧
    (f 6 * 6  = 2 * 6 * 8 * (-77)) := by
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
