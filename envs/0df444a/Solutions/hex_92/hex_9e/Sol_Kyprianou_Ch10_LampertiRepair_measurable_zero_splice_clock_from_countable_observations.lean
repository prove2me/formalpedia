-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.measurable_zero_splice_clock_from_countable_observations
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:52:59.318237+00:00
-- url     : https://prove2.me/submissions/1eae1021-2d56-4c25-9fc9-51b4fb5910da

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℝ≥0 → Ω → ℝ≥0∞) (hH : ∀ t, Measurable (H t))
    (L : Ω → ℝ≥0∞)
    (hL : ∀ᵐ w ∂P, ∀ t : ℝ≥0, H t w = 0 ↔ L w ≤ (t : ℝ≥0∞)) :
    ∃ B : Ω → ℝ≥0∞, Measurable B ∧ ∀ᵐ w ∂P, B w = L w := by
  let r (q : ℚ) : ℝ≥0 := Real.toNNReal q
  let f (q : ℚ) (w : Ω) : ℝ≥0∞ := if H (r q) w = 0 then (r q : ℝ≥0∞) else ⊤
  let B (w : Ω) := ⨅ q : ℚ, f q w
  have hf (q : ℚ) : Measurable (f q) :=
    measurable_const.piecewise (hH _ (measurableSet_singleton 0)) measurable_const
  refine ⟨B,Measurable.iInf hf,?_⟩
  filter_upwards [hL] with w hw
  change (⨅ q : ℚ, f q w) = L w
  refine le_antisymm ?_ (le_iInf fun q => ?_)
  · by_contra! h
    obtain ⟨q,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    have hq : H (r q) w = 0 := (hw (r q)).mpr h₁.le
    have hh := iInf_le (fun q' => f q' w) q
    simp only [f,hq,if_true] at hh
    exact h₂.not_ge hh
  · by_cases h : H (r q) w = 0
    · simpa only [f,h,if_true] using (hw (r q)).mp h
    · simp [f,h]
