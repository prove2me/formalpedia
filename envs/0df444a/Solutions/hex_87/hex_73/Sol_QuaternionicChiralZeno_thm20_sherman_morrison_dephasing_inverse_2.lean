-- Prove2me | solution 2 for QuaternionicChiralZeno.thm20_sherman_morrison_dephasing_inverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:27.398752+00:00
-- url     : https://prove2.me/submissions/557f8976-64bf-4122-8c16-46e6cca9ec32

import Mathlib
import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat
theorem solution (N : Int) :
    -- Diagonal entry: 4*(N+1) + (N-2)*(-1) = 3*(N+2)
    -- Off-diagonal entry: 4*(-1) + 1*(N+1) + (N-3)*(-1) = 0
    (4 * (N + 1) - (N - 2) = 3 * (N + 2)) ∧
    (-4 + (N + 1) - (N - 3) = 0) := by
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
