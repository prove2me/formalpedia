-- Prove2me | solution 1 for Kyprianou.Ch04.strictThresholdIntegralRightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:15:13.205077+00:00
-- url     : https://prove2.me/submissions/c2c688f9-f3b4-4ea8-87e0-93102a1877f5

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Theorems.hex_f5.hex_e8.Thm_Kyprianou_Ch04_strictThresholdScalarRightV1
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Strict upper threshold integrals of an integrable function are right continuous by dominated convergence. -/
theorem solution {E : Type} [MeasurableSpace E] (μ : Measure E)
    (x g : E → ℝ) (hx : Measurable x) (hg : Integrable g μ) (a : ℝ) :
    ContinuousWithinAt (fun r : ℝ => ∫ z in {z | r < x z}, g z ∂μ) (Ici a) a := by
  let F (r : ℝ) := {z | r < x z}.indicator g
  have hms (r : ℝ) : MeasurableSet {z | r < x z} := measurableSet_lt measurable_const hx
  have hm (r : ℝ) : AEStronglyMeasurable (F r) μ := hg.aestronglyMeasurable.indicator (hms r)
  have hb (r : ℝ) : ∀ᵐ z ∂μ, ‖F r z‖ ≤ ‖g z‖ := by
    filter_upwards with z
    by_cases h : r < x z <;> simp [F,Set.indicator_apply,h]
  have hl : ∀ᵐ z ∂μ, Tendsto (fun r => F r z) (𝓝[Ici a] a) (𝓝 (F a z)) :=
    Eventually.of_forall fun z => by
      simpa [F,Set.indicator_apply] using
        Kyprianou.Ch04.strictThresholdScalarRightV1 (x z) (g z) a
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun r z => F r z) (f := F a) (fun z => ‖g z‖)
    (Eventually.of_forall hm) (Eventually.of_forall hb) hg.norm hl
  have he (r : ℝ) : (∫ z, F r z ∂μ) = ∫ z in {z | r < x z}, g z ∂μ :=
    integral_indicator (hms r)
  simpa only [he,ContinuousWithinAt] using hd
