-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.weightedAtomlessThresholdStrictV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:46:15.529545+00:00
-- url     : https://prove2.me/submissions/da6b1364-8eac-4040-b784-4cfcbfa69445

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (ν : Measure ℝ≥0) [SFinite ν] [NullSingletonClass ν]
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f t * P {ω | τ ω < (t : WithTop ℝ≥0)} ∂ν) =
      ∫⁻ t, f t * P {ω | τ ω ≤ (t : WithTop ℝ≥0)} ∂ν := by
  let K₁ (t : ℝ≥0) (ω : Ω) := if τ ω < (t : WithTop ℝ≥0) then f t else 0
  let K₂ (t : ℝ≥0) (ω : Ω) := if τ ω ≤ (t : WithTop ℝ≥0) then f t else 0
  have hK₁ : Measurable (Function.uncurry K₁) :=
    Measurable.ite (measurableSet_lt (hτ.comp measurable_snd)
      (WithTop.measurable_coe.comp measurable_fst)) (hf.comp measurable_fst) measurable_const
  have hK₂ : Measurable (Function.uncurry K₂) :=
    Measurable.ite (measurableSet_le (hτ.comp measurable_snd)
      (WithTop.measurable_coe.comp measurable_fst)) (hf.comp measurable_fst) measurable_const
  have h1 (t : ℝ≥0) : (∫⁻ ω, K₁ t ω ∂P) = f t * P {ω | τ ω < (t : WithTop ℝ≥0)} :=
    by
      have he : (fun ω => K₁ t ω) = {ω | τ ω < (t : WithTop ℝ≥0)}.indicator (fun _ => f t) := by
        funext ω
        change (if τ ω < (t : WithTop ℝ≥0) then f t else 0) = _
        by_cases h : τ ω < (t : WithTop ℝ≥0)
        · rw [if_pos h,indicator_of_mem (show ω ∈ {w | τ w < (t : WithTop ℝ≥0)} from h)]
        · rw [if_neg h,indicator_of_notMem (show ω ∉ {w | τ w < (t : WithTop ℝ≥0)} from h)]
      rw [he]
      exact lintegral_indicator_const (measurableSet_lt hτ measurable_const) _
  have h2 (t : ℝ≥0) : (∫⁻ ω, K₂ t ω ∂P) = f t * P {ω | τ ω ≤ (t : WithTop ℝ≥0)} :=
    by
      have he : (fun ω => K₂ t ω) = {ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator (fun _ => f t) := by
        funext ω
        change (if τ ω ≤ (t : WithTop ℝ≥0) then f t else 0) = _
        by_cases h : τ ω ≤ (t : WithTop ℝ≥0)
        · rw [if_pos h,indicator_of_mem (show ω ∈ {w | τ w ≤ (t : WithTop ℝ≥0)} from h)]
        · rw [if_neg h,indicator_of_notMem (show ω ∉ {w | τ w ≤ (t : WithTop ℝ≥0)} from h)]
      rw [he]
      exact lintegral_indicator_const (measurableSet_le hτ measurable_const) _
  simp_rw [← h1, ← h2]
  rw [lintegral_lintegral_swap hK₁.aemeasurable, lintegral_lintegral_swap hK₂.aemeasurable]
  apply lintegral_congr
  intro ω
  apply lintegral_congr_ae
  have hne : ∀ᵐ t : ℝ≥0 ∂ν, τ ω ≠ (t : WithTop ℝ≥0) := by
    cases h : τ ω with
    | top => exact Eventually.of_forall (fun (t : ℝ≥0) => (show (⊤ : WithTop ℝ≥0) ≠ (t : WithTop ℝ≥0) from WithTop.coe_ne_top.symm))
    | coe r =>
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := ν) r)] with t ht
      have hn : t ≠ r := ht
      exact fun he => hn (WithTop.coe_inj.mp he).symm
  filter_upwards [hne] with t ht
  exact if_congr (lt_iff_le_and_ne.trans (and_iff_left ht)) rfl rfl
