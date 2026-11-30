-- Prove2me | solution 2 for LogSobolev.sqrtTerm_ge_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:19.242957+00:00
-- url     : https://prove2.me/submissions/adf81095-462f-464b-9e61-8dd3c449c44c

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
namespace LogSobolev
theorem _root_.solution (t : ℝ) : 0 ≤ sqrtTerm t := by
  unfold sqrtTerm
  have h' : sqrt (1 - t^2) ≤ 1 := by
    rw [sqrt_le_one]
    nlinarith [sq_nonneg t]
  linarith
end LogSobolev
