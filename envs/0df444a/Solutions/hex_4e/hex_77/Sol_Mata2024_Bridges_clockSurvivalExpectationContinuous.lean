-- Prove2me | solution 1 for Mata2024.Bridges.clockSurvivalExpectationContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:28.768818+00:00
-- url     : https://prove2.me/submissions/24b4063d-1aef-4c9b-806a-739e19a479c8

import Mathlib
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (T : ℝ→A→ℝ≥0∞) (V : A→ℝ≥0∞) (hmT : ∀ x,Measurable (T x)) (hmV : Measurable V)
    (x : ℝ) (hx : ∀ᵐ a ∂μ, ContinuousAt (fun y => T y a) x)
    (hV : ∀ᵐ a ∂μ,V a≠T x a) :
    ContinuousAt (fun y => ∫ a,if V a<T y a then (1:ℝ) else 0 ∂μ) x := by
  let G (y : ℝ) (a : A) := if V a<T y a then (1:ℝ) else 0
  have hm (y : ℝ) : Measurable (G y) := Measurable.ite
    (measurableSet_lt hmV (hmT y)) measurable_const measurable_const
  have h (y : ℝ) (a : A) : ‖G y a‖ ≤ 1 := by unfold G; split <;> simp
  change Tendsto (fun y => ∫ a,G y a ∂μ) (𝓝 x) (𝓝 (∫ a,G x a ∂μ))
  apply tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall (fun y => (hm y).aestronglyMeasurable))
    ⟨1,Eventually.of_forall (fun y => ae_of_all _ (h y))⟩
  filter_upwards [hx,hV] with a ha hv
  rcases hv.lt_or_gt with h|h
  · have H : ∀ᶠ y in 𝓝 x,V a<T y a := ha.eventually_const_lt h
    apply tendsto_const_nhds.congr'
    exact H.mono (fun _ hy => by dsimp only [G]; rw [if_pos h,if_pos hy])
  · have H : ∀ᶠ y in 𝓝 x,T y a<V a := ha.eventually_lt_const h
    apply tendsto_const_nhds.congr'
    exact H.mono (fun _ hy => by dsimp only [G]; rw [if_neg h.not_gt,if_neg hy.not_gt])
