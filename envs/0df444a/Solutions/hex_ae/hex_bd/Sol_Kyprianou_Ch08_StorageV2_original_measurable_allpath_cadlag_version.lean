-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.original_measurable_allpath_cadlag_version
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:28:47.53102+00:00
-- url     : https://prove2.me/submissions/b75a4512-9290-4e00-a9b1-4d27664c3f63

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_db.hex_43.Thm_Kyprianou_Ch03_levyCommonMeasurableVersionV1
import Mathlib.MeasureTheory.Measure.MeasureSpace

set_option autoImplicit false
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ Z 0 = (fun _ => 0) ∧
      (∀ ω, IsCadlag (fun t => Z t ω)) ∧ (∀ᵐ ω ∂P, ∀ t, Z t ω = X t ω) := by
  classical
  obtain ⟨Y, hY, hMeas, hEq⟩ := Kyprianou.Ch03.levyCommonMeasurableVersionV1 P X hX
  obtain ⟨N, hNsub, hNmeas, hNnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hY.cadlag_ae)
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else Y t ω
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.mp hNnull
  refine ⟨Z, fun t => Measurable.ite hNmeas measurable_const (hMeas t), ?_, ?_, ?_⟩
  · funext ω
    simp [Z, hY.start_zero]
  · intro ω
    by_cases hω : ω ∈ N
    · simpa only [Z, hω, if_true] using (show IsCadlag (fun _ : ℝ≥0 => (0 : ℝ)) from
        fun _ => ⟨continuousWithinAt_const, ⟨0, tendsto_const_nhds⟩⟩)
    · have hc : IsCadlag (fun t => Y t ω) := by
        by_contra h
        exact hω (hNsub h)
      simpa only [Z, hω, if_false] using hc
  · filter_upwards [hEq, hNae] with ω hω hN t
    simpa only [Z, hN, if_false] using hω t
