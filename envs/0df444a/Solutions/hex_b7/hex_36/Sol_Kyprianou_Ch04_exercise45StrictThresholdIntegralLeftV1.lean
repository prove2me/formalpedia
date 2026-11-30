-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45StrictThresholdIntegralLeftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:03:43.500802+00:00
-- url     : https://prove2.me/submissions/b5b7dd22-779d-46e7-8f16-395ff0f302a1

import Theorems.hex_45.hex_89.Thm_Kyprianou_Ch04_exercise45StrictScalarLeftV1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- As strict thresholds approach from below, the limiting integral retains the boundary. -/
theorem solution {E : Type} [MeasurableSpace E] (μ : Measure E)
    (x g : E → ℝ) (hx : Measurable x) (hg : Integrable g μ) (a : ℝ) :
    Tendsto (fun r : ℝ => ∫ z in {z | r < x z}, g z ∂μ)
      (nhdsWithin a (Iio a)) (nhds (∫ z in {z | a ≤ x z}, g z ∂μ)) := by
  let F (r : ℝ) := {z | r < x z}.indicator g
  let G := {z | a ≤ x z}.indicator g
  have hms (r : ℝ) : MeasurableSet {z | r < x z} := measurableSet_lt measurable_const hx
  have hm (r : ℝ) : AEStronglyMeasurable (F r) μ := hg.aestronglyMeasurable.indicator (hms r)
  have hb (r : ℝ) : ∀ᵐ z ∂μ, ‖F r z‖ ≤ ‖g z‖ := by
    filter_upwards with z
    by_cases h : r < x z <;> simp [F,Set.indicator_apply,h]
  have hl : ∀ᵐ z ∂μ, Tendsto (fun r => F r z) (nhdsWithin a (Iio a)) (nhds (G z)) := by
    exact Eventually.of_forall fun z => by
      simpa [F,G,Set.indicator_apply] using
        Kyprianou.Ch04.exercise45StrictScalarLeftV1 (x z) (g z) a
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun r z => F r z) (f := G) (fun z => ‖g z‖)
    (Eventually.of_forall hm) (Eventually.of_forall hb) hg.norm hl
  have he (r : ℝ) : (∫ z, F r z ∂μ) = ∫ z in {z | r < x z}, g z ∂μ :=
    integral_indicator (hms r)
  have hG : (∫ z, G z ∂μ) = ∫ z in {z | a ≤ x z}, g z ∂μ :=
    integral_indicator (measurableSet_le measurable_const hx)
  simpa only [he,hG] using hd
