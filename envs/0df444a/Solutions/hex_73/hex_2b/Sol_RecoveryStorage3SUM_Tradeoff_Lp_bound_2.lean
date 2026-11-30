-- Prove2me | solution 2 for RecoveryStorage3SUM.Tradeoff.Lp_bound
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:20:48.261215+00:00
-- url     : https://prove2.me/submissions/f8ec4e4a-9475-4328-8a7d-709948cd1e45

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

theorem solution (n δ p : ℝ) (hn : 1 < n)
    (hp : p < 2 * n ^ (2 - δ) * Real.log n ^ 3) :
    6 * n ^ δ * Real.log n ^ 2 * p < 12 * n ^ (2 : ℝ) * Real.log n ^ 5 := by
  have hn0 : 0 < n := lt_trans zero_lt_one hn
  have hlog : 0 < Real.log n := Real.log_pos hn
  have h6 : (0 : ℝ) < 6 := by norm_num
  have hfactor : 0 < 6 * n ^ δ * Real.log n ^ 2 :=
    mul_pos (mul_pos h6 (Real.rpow_pos_of_pos hn0 δ)) (pow_pos hlog 2)
  have hexp : δ + (2 - δ) = (2 : ℝ) := by ring
  calc
    _ < (6 * n ^ δ * Real.log n ^ 2) * (2 * n ^ (2 - δ) * Real.log n ^ 3) :=
      mul_lt_mul_of_pos_left hp hfactor
    _ = 12 * (n ^ δ * n ^ (2 - δ)) * Real.log n ^ 5 := by ring
    _ = _ := by rw [← Real.rpow_add hn0, hexp]


