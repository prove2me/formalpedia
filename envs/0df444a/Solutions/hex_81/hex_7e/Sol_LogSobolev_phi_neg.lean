-- Prove2me | solution 1 for LogSobolev.phi_neg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-30T13:25:10.549121+00:00
-- url     : https://prove2.me/submissions/c8b588bf-509c-4f37-b227-a363ae541d01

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

theorem solution (t : ℝ) : LogSobolev.phi (-t) = LogSobolev.phi t := by
  unfold LogSobolev.phi LogSobolev.gPlus LogSobolev.gMinus
  rw [show (1 : ℝ) + -t = 1 - t by ring]
  rw [show (1 : ℝ) - -t = 1 + t by ring]
  ring