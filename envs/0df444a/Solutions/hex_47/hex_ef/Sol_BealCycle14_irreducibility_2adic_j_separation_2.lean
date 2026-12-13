-- Prove2me | solution 2 for BealCycle14.irreducibility_2adic_j_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:10.554059+00:00
-- url     : https://prove2.me/submissions/985f669d-7309-42b0-8f53-ccd45d1ad508

import Mathlib
import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14
theorem solution :
    -- For v_2(ab) = 1: v_2(c_4) >= 6, v_2(Delta) = 4 => v_2(j) >= 14 > 0;
    -- For 4 | ab: v_2(c_4) = 5, v_2(Delta) = 4 => v_2(j) = 11 > 0;
    -- Both X_0(14)(Q) j-invariants -3^3*5^3 and 3^3*5^3*17^3 have v_2 = 0 and v_5 = 3 (vs v_5(j) = 0)!
    3 * 6 - 4 = 14 ∧ 3 * 5 - 4 = 11 ∧
    vpInt (-(3 ^ 3 * 5 ^ 3)) 2 = 0 ∧
    vpInt (3 ^ 3 * 5 ^ 3 * 17 ^ 3) 2 = 0 ∧
    vpInt (-(3 ^ 3 * 5 ^ 3)) 5 = 3 ∧
    vpInt (3 ^ 3 * 5 ^ 3 * 17 ^ 3) 5 = 3 := by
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
