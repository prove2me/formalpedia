-- Prove2me | solution 1 for Kyprianou.Ch05.levyClosedRangeMeasurableGraphV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:29:24.305856+00:00
-- url     : https://prove2.me/submissions/d4697e7d-73e4-4d14-98c3-92e7d06c2b67

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_db.hex_43.Thm_Kyprianou_Ch03_levyCommonMeasurableVersionV1
import Theorems.hex_09.hex_25.Thm_Kyprianou_Ch05_rightContinuousClampedDenseRangeV1
import Theorems.hex_c1.hex_66.Thm_Kyprianou_Ch05_measurableClosedCountableRangeGraphV1
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Choose a common measurable version of the Levy process and a dense sequence of observation times clamped to the horizon. The measurable countable closed-range graph has closed sections and agrees almost surely with the original path closure by right continuity. Nullity and inclusion follow. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hRange : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      volume (closure ((fun t => X t ω) '' Icc 0 T)) = 0)
    (T : ℝ≥0) :
    ∃ A : Set (Ω × ℝ), MeasurableSet A ∧
      (∀ ω, IsClosed (Prod.mk ω ⁻¹' A)) ∧
      (∀ᵐ ω ∂P, volume (Prod.mk ω ⁻¹' A) = 0) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (ω, X t ω) ∈ A) := by
  obtain ⟨Y, hY, hm, he⟩ := Kyprianou.Ch03.levyCommonMeasurableVersionV1 P X hX
  obtain ⟨grid, hd⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  let A : Set (Ω × ℝ) := {p | p.2 ∈ closure (range (fun n : ℕ => Y (min (grid n) T) p.1))}
  have hA : MeasurableSet A :=
    Kyprianou.Ch05.measurableClosedCountableRangeGraphV1
      (fun n => Y (min (grid n) T)) (fun n => hm _)
  have hEq : ∀ᵐ ω ∂P, Prod.mk ω ⁻¹' A = closure ((fun t => X t ω) '' Icc 0 T) := by
    filter_upwards [he, hY.cadlag_ae] with ω hw hc
    change closure (range (fun n : ℕ => Y (min (grid n) T) ω)) =
      closure ((fun t => X t ω) '' Icc 0 T)
    rw [← Kyprianou.Ch05.rightContinuousClampedDenseRangeV1
      (fun t => Y t ω) grid hd T (fun t => (hc t).1)]
    simp only [hw]
  refine ⟨A, hA, fun ω => ?_, ?_, ?_⟩
  · change IsClosed (closure (range (fun n : ℕ => Y (min (grid n) T) ω)))
    exact isClosed_closure
  · filter_upwards [hEq, hRange] with ω heq hn
    rw [heq]
    exact hn T
  · filter_upwards [hEq] with ω heq t ht
    change X t ω ∈ Prod.mk ω ⁻¹' A
    rw [heq]
    exact subset_closure ⟨t, ht, rfl⟩

