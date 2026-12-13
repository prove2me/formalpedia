-- Prove2me | solution 2 for BealCycle14.sg_forced_divisibility_q11_and_q59
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:27.084625+00:00
-- url     : https://prove2.me/submissions/0955321e-ecec-4e47-ace8-db65ada556ab

import Mathlib
import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14
theorem solution :
    -- On x^{25r} +- y^{25m} = z^p (q = 11): (a,b) in {0, +-1}^2; (1,-1) killed by 5-smoothness,
    -- (1,1) gives a_{11}(W_{1,1}) = +4 vs a_{11}(200b1) = -4 (diff = 8 = 2^3) => 11 | xy for all p >= 7, p != 11!
    -- On x^{145r} +- y^{145m} = z^p (q = 59): (1,-1) killed by 5-smoothness,
    -- (1,1) gives a_{59}(W_{1,1}) = +12 vs a_{59}(200b1) = -12 (diff = 24 = 2^3*3) => 59 | xy for all p >= 7, p != 59!
    ap200b1 11 = -4 ∧ apW 1 1 11 = 4 ∧ maxPrimeFactor ((4 - (-4) : Int).natAbs) <= 5 ∧
    ap200b1 59 = -12 ∧ apW 1 1 59 = 12 ∧ maxPrimeFactor ((12 - (-12) : Int).natAbs) <= 5 ∧
    is5SmoothMultKill 11 = true ∧ is5SmoothMultKill 59 = true := by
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
