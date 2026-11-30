-- Prove2me | solution 1 for BernoulliLSI.integral_eq_integral_condMeanLast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:26:36.759364+00:00
-- url     : https://prove2.me/submissions/024d68d2-6af9-4237-b3be-f05fdad322ae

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
import Theorems.hex_ca.hex_51.Thm_BernoulliLSI_bernoulli_integral_succ_split

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∫ ε, f ε ∂(bernoulliUniform (n+1)) = ∫ ε', condMeanLast f ε' ∂(bernoulliUniform n) := by
  rw [bernoulli_integral_succ_split]
  congr 1
end BernoulliLSI
