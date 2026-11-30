-- Prove2me | solution 1 for LogSobolev.deriv_phi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:59:57.87945+00:00
-- url     : https://prove2.me/submissions/99f76a71-e3fb-44c3-9ba4-1f3e47f525eb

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
import Theorems.hex_93.hex_32.Thm_LogSobolev_deriv_gPlus
import Theorems.hex_00.hex_42.Thm_LogSobolev_deriv_gMinus

set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev
namespace LogSobolev
theorem _root_.solution {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv phi t = log (1 + t) - log (1 - t) := by
  unfold phi
  have h_deriv : deriv (fun t => gPlus t + gMinus t) t =
      deriv gPlus t + deriv gMinus t :=
    deriv_add (differentiableAt_gPlus ht.1) (differentiableAt_gMinus ht.2)
  rw [h_deriv, deriv_gPlus ht.1, deriv_gMinus ht.2]
  ring
end LogSobolev
