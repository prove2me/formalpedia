-- Prove2me | solution 1 for BernoulliLSI.last_coord_gradient_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:14:02.040822+00:00
-- url     : https://prove2.me/submissions/9616d7f9-aed1-458c-b490-3da4a62edb45

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Theorems.hex_42.hex_59.Thm_BernoulliLSI_flipCoord_last_snoc

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ)
    (ε' : Fin n → Bool) (b : Bool) :
    (h (Fin.snoc ε' b) - h (flipCoord (Fin.last n) (Fin.snoc ε' b)))^2 =
    (h (Fin.snoc ε' b) - h (Fin.snoc ε' (!b)))^2 := by
  rw [flipCoord_last_snoc]
end BernoulliLSI
