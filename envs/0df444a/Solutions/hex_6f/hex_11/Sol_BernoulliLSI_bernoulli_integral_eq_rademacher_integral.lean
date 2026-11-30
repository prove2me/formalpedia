-- Prove2me | solution 1 for BernoulliLSI.bernoulli_integral_eq_rademacher_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:14:56.904011+00:00
-- url     : https://prove2.me/submissions/7bdc2168-73f9-4fb6-b93e-bff8779f5ecf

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
import Theorems.hex_6a.hex_2e.Thm_BernoulliLSI_measurable_toRademacher
import Theorems.hex_42.hex_8e.Thm_BernoulliLSI_continuous_rademacherSumProd
import Theorems.hex_d1.hex_b6.Thm_BernoulliLSI_bernoulliUniform_map_toRademacher

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
open EfronSteinApp GaussianPoincare
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} [NeZero n]
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ε, f (rademacherSumProd n (toRademacher ε)) ∂(bernoulliUniform n) =
    ∫ x, f (rademacherSumProd n x) ∂(rademacherProductMeasure n) := by
  -- Use the measure equality and integral_map
  rw [← bernoulliUniform_map_toRademacher]
  rw [integral_map measurable_toRademacher.aemeasurable]
  -- f ∘ rademacherSumProd is continuous hence AEStronglyMeasurable
  exact (hf.comp (continuous_rademacherSumProd n)).aestronglyMeasurable
end BernoulliLSI
