-- Prove2me | solution 2 for Mata2024.Bridges.clockSurvivalExpectationContinuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:49:55.357899+00:00
-- url     : https://prove2.me/submissions/5b12e771-898c-40e6-88f9-f7861783072a

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (T : ℝ→A→ℝ≥0∞) (V : A→ℝ≥0∞) (hmT : ∀ x,Measurable (T x)) (hmV : Measurable V)
    (x : ℝ) (hx : ∀ᵐ a ∂μ, ContinuousAt (fun y => T y a) x)
    (hV : ∀ᵐ a ∂μ,V a≠T x a) :
    ContinuousAt (fun y => ∫ a,if V a<T y a then (1:ℝ) else 0 ∂μ) x := by
  refine continuousAt_of_dominated (bound := fun _ => (1:ℝ)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun y => ?_
    have : MeasurableSet {a | V a < T y a} := measurableSet_lt hmV (hmT y)
    exact (Measurable.ite this measurable_const measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    refine Eventually.of_forall fun a => ?_
    simp only [Real.norm_eq_abs]
    split_ifs <;> simp
  · exact integrable_const _
  · filter_upwards [hx, hV] with a ha hva
    rcases lt_or_gt_of_ne hva with h | h
    · have : ∀ᶠ y in 𝓝 x, T y a ∈ Ioi (V a) := ha.eventually (Ioi_mem_nhds h)
      refine tendsto_const_nhds.congr' ?_
      · filter_upwards [this] with y hy
        have hy' : V a < T y a := hy
        have hx' : V a < T x a := h
        simp [hy', hx']
    · have : ∀ᶠ y in 𝓝 x, T y a ∈ Iio (V a) := ha.eventually (Iio_mem_nhds h)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [this] with y hy
      have hy' : ¬ V a < T y a := not_lt.2 (le_of_lt hy)
      have hx' : ¬ V a < T x a := not_lt.2 (le_of_lt h)
      simp [hy', hx']
