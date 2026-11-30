-- Prove2me | solution 1 for BernoulliLSI.binaryKLfromUniform_convexOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:17:21.300233+00:00
-- url     : https://prove2.me/submissions/0c826ece-b761-4d20-bf97-bd555b94bf9b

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

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) binaryKLfromUniform := by
  have hconc := Real.strictConcave_binEntropy.concaveOn
  -- -binEntropy is convex, so log 2 - binEntropy is also convex
  have h1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun p => -Real.binEntropy p) := hconc.neg
  have h2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun _ => Real.log 2) :=
    convexOn_const _ (convex_Icc (0 : ℝ) 1)
  have h3 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun p => Real.log 2 + (-Real.binEntropy p)) :=
    h2.add h1
  convert h3 using 1
  ext p
  unfold binaryKLfromUniform
  ring
end BernoulliLSI
