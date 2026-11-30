-- Prove2me | solution 1 for LogSobolev.differentiableAt_phi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:58:46.171867+00:00
-- url     : https://prove2.me/submissions/1e859162-3f81-40d1-be8a-df9b2deda5fb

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
import Theorems.hex_23.hex_7c.Thm_LogSobolev_differentiableAt_gPlus
import Theorems.hex_cd.hex_f1.Thm_LogSobolev_differentiableAt_gMinus

set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev
namespace LogSobolev
theorem _root_.solution {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ phi t := by
  unfold phi
  exact (differentiableAt_gPlus ht.1).add (differentiableAt_gMinus ht.2)
end LogSobolev
