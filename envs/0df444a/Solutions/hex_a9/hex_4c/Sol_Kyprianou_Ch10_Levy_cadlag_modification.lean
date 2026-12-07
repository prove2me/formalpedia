-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.cadlag_modification
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:11:52.720646+00:00
-- url     : https://prove2.me/submissions/86382155-f507-4e30-9b72-65c590123062

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : ProbabilityTheory.IsLevyProcess X P)
    (hXmeas : ∀ t, Measurable (X t)) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      (∀ ω, ProbabilityTheory.IsCadlag (fun t => Y t ω)) ∧
      (∀ t, ∀ᵐ ω ∂P, Y t ω = X t ω) ∧
      Y 0 = (fun _ => 0) ∧
      (∀ t, Measurable (Y t)) := by
  classical
  -- Measurable good set: complement of the measurable hull of the bad set.
  -- It is a measurable subset of the cadlag good set, of full measure.
  set G : Set Ω := {ω | ProbabilityTheory.IsCadlag (fun t => X t ω)} with hGdef
  set G' : Set Ω := (MeasureTheory.toMeasurable P Gᶜ)ᶜ with hG'def
  have hG'meas : MeasurableSet G' :=
    (measurableSet_toMeasurable P Gᶜ).compl
  have hG'sub : G' ⊆ G := by
    intro ω hω
    by_contra hωbad
    exact hω (MeasureTheory.subset_toMeasurable P Gᶜ hωbad)
  have hbad0 : P Gᶜ = 0 := by
    have h := MeasureTheory.ae_iff.mp hX.cadlag_ae
    exact h
  have hG'null : P G'ᶜ = 0 := by
    have hcc : G'ᶜ = MeasureTheory.toMeasurable P Gᶜ := by
      rw [hG'def, compl_compl]
    rw [hcc, MeasureTheory.measure_toMeasurable]
    exact hbad0
  refine ⟨fun t ω => if ω ∈ G' then X t ω else 0, ?_, ?_, ?_, ?_⟩
  · intro ω
    by_cases hω : ω ∈ G'
    · simp only [hω, if_true]
      exact hG'sub hω
    · simp only [hω, if_false]
      intro t
      exact ⟨continuousWithinAt_const, 0, tendsto_const_nhds⟩
  · intro t
    rw [MeasureTheory.ae_iff]
    apply MeasureTheory.measure_mono_null _ hG'null
    intro ω hω
    by_contra hcon
    simp only [Set.mem_compl_iff, not_not] at hcon
    exact hω (if_pos hcon)
  · funext ω
    by_cases hω : ω ∈ G'
    · have h0 : X 0 ω = 0 := congrFun hX.start_zero ω
      simp [hω, h0]
    · simp [hω]
  · intro t
    exact Measurable.ite hG'meas (hXmeas t) measurable_const
