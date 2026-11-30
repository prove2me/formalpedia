-- Prove2me | solution 1 for BernoulliLSI.entropy_bernoulli_eq_rademacher
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:28:59.219762+00:00
-- url     : https://prove2.me/submissions/099ec11d-4114-4a41-9c08-147cee8aeaa8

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
    {g : RademacherSpace n → ℝ} (hg : Continuous g) :
    LogSobolev.entropy (bernoulliUniform n) (fun ε => (g (toRademacher ε))^2) =
    LogSobolev.entropy (rademacherProductMeasure n) (fun x => (g x)^2) := by
  -- Use the measure isomorphism: bernoulliUniform.map toRademacher = rademacherProductMeasure
  unfold LogSobolev.entropy
  -- The function g² is continuous, hence strongly measurable
  have hgsq : Continuous (fun x => (g x)^2) := hg.pow 2
  have hglog : Continuous (fun x => (g x)^2 * log ((g x)^2)) := hgsq.mul_log
  -- We show each integral part is equal using integral_map
  have h1 : ∫ x, (g x)^2 * log ((g x)^2) ∂(rademacherProductMeasure n) =
            ∫ ε, (g (toRademacher ε))^2 * log ((g (toRademacher ε))^2) ∂(bernoulliUniform n) := by
    rw [← bernoulliUniform_map_toRademacher]
    rw [integral_map measurable_toRademacher.aemeasurable hglog.aestronglyMeasurable]
  have h2 : ∫ x, (g x)^2 ∂(rademacherProductMeasure n) =
            ∫ ε, (g (toRademacher ε))^2 ∂(bernoulliUniform n) := by
    rw [← bernoulliUniform_map_toRademacher]
    rw [integral_map measurable_toRademacher.aemeasurable hgsq.aestronglyMeasurable]
  rw [h1, h2]
end BernoulliLSI
