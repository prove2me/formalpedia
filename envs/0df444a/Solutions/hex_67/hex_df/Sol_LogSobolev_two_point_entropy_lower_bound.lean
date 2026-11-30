-- Prove2me | solution 1 for LogSobolev.two_point_entropy_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:15.029925+00:00
-- url     : https://prove2.me/submissions/3f1327e9-721d-4c0d-a8f8-fc595224c43b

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
import Theorems.hex_50.hex_ab.Thm_LogSobolev_two_point_inequality

set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev
namespace LogSobolev
theorem _root_.solution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -(sqrt a - sqrt b)^2 / 2 ≤
    (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2) := by
  have h := two_point_inequality ha hb
  linarith
end LogSobolev
