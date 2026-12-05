-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.jointlyMeasurableWeightedKilledOccupationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:59:27.714296+00:00
-- url     : https://prove2.me/submissions/702a668c-d4d0-4dec-b889-9be9960dc249

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology Pointwise Classical
set_option autoImplicit false

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [SFinite P] (μ : Measure ℝ≥0) [SFinite μ]
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (Y : ℝ≥0 → Ω → E) (hY : Measurable (Function.uncurry Y))
    (W : ℝ≥0 → ℝ≥0∞) (hW : Measurable W) :
    ∃ U : Measure E, ∀ A : Set E, MeasurableSet A →
      (U A = ∫⁻ t, W t * P {w | (t : WithTop ℝ≥0) < τ w ∧ Y t w ∈ A} ∂μ) ∧
      U A = ∫⁻ w, ∫⁻ t,
        if (t : WithTop ℝ≥0) < τ w ∧ Y t w ∈ A then W t else 0 ∂μ ∂P := by
  classical
  let S : Set (ℝ≥0 × Ω) := {p | (p.1 : WithTop ℝ≥0) < τ p.2}
  have hS : MeasurableSet S :=
    measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) (hτ.comp measurable_snd)
  let W' : ℝ≥0 × Ω → ℝ≥0∞ := fun p => W p.1
  let f := S.indicator W'
  let U := ((μ.prod P).withDensity f).map (Function.uncurry Y)
  refine ⟨U,fun A hA => ?_⟩
  let V := Function.uncurry Y ⁻¹' A
  have hV : MeasurableSet V := hY hA
  let F := (S ∩ V).indicator W'
  have hF : Measurable F := (hW.comp measurable_fst).indicator (hS.inter hV)
  have hin (p : ℝ≥0 × Ω) :
      F p = if (p.1 : WithTop ℝ≥0) < τ p.2 ∧ Y p.1 p.2 ∈ A then W p.1 else 0 := by
    have hm : p ∈ S ∩ V ↔ (p.1 : WithTop ℝ≥0) < τ p.2 ∧ Y p.1 p.2 ∈ A := Iff.rfl
    by_cases h : (p.1 : WithTop ℝ≥0) < τ p.2 ∧ Y p.1 p.2 ∈ A
    · rw [if_pos h]
      exact indicator_of_mem (hm.mpr h) _
    · rw [if_neg h]
      exact indicator_of_notMem (h ∘ hm.mp) _
  have hU : U A = ∫⁻ p, F p ∂(μ.prod P) := by
    change ((μ.prod P).withDensity f).map (Function.uncurry Y) A = _
    rw [Measure.map_apply hY hA, withDensity_apply f hV, ← lintegral_indicator hV]
    apply lintegral_congr
    intro p
    by_cases hv : p ∈ V <;> by_cases hs : p ∈ S <;>
      simp [F,f,indicator, hv,hs]
  constructor
  · rw [hU,lintegral_prod _ hF.aemeasurable]
    apply lintegral_congr
    intro t
    have hm : MeasurableSet {w | (t : WithTop ℝ≥0) < τ w ∧ Y t w ∈ A} :=
      (hS.inter hV).preimage (measurable_const.prodMk measurable_id)
    change (∫⁻ w, F (t,w) ∂P) = _
    simp only [hin]
    let B : Set Ω := {w | (t : WithTop ℝ≥0) < τ w ∧ Y t w ∈ A}
    calc
      _ = ∫⁻ w, B.indicator (fun _ => W t) w ∂P := by
        apply lintegral_congr
        intro w
        by_cases h : (t : WithTop ℝ≥0) < τ w ∧ Y t w ∈ A
        · rw [if_pos h,indicator_of_mem (show w ∈ B from h)]
        · rw [if_neg h,indicator_of_notMem (show w ∉ B from h)]
      _ = _ := by rw [lintegral_indicator hm,lintegral_const,Measure.restrict_apply_univ]
  · rw [hU,lintegral_prod_symm _ hF.aemeasurable]
    simp only [hin]
