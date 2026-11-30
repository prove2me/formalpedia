-- Prove2me | solution 1 for LogSobolev.sqrtTerm_ge_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-30T13:25:42.796299+00:00
-- url     : https://prove2.me/submissions/80dfef21-bd73-4208-9b13-898a37646b38

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint

set_option autoImplicit false

open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev

theorem solution (t : ℝ) : 0 ≤ sqrtTerm t := by
  unfold sqrtTerm
  by_cases h : 1 - t ^ 2 < 0
  · rw [Real.sqrt_eq_zero_of_nonpos h.le]
    norm_num
  · push_neg at h
    have hsqrt : Real.sqrt (1 - t ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)]
      nlinarith [sq_nonneg t]
    nlinarith