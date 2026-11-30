-- Prove2me | solution 1 for Kyprianou.Ch05.levyCompactRangeTightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:42:44.58628+00:00
-- url     : https://prove2.me/submissions/b4238acc-05a5-4e5a-bd90-f2057da129ae

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_db.hex_43.Thm_Kyprianou_Ch03_levyCommonMeasurableVersionV1
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Theorems.hex_09.hex_25.Thm_Kyprianou_Ch05_rightContinuousClampedDenseRangeV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Compact-time ranges of a cadlag Levy process are bounded almost surely. Use measurable dense clamped observations and continuity from above to obtain a measurable exceptional set of arbitrarily small probability outside which the whole compact-time range is uniformly bounded. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (T : ℝ≥0) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (R : ℝ) (B : Set Ω), 0 ≤ R ∧ MeasurableSet B ∧ P B < ε ∧
      (∀ᵐ w ∂P, w ∉ B → ∀ t ∈ Icc 0 T, |X t w| ≤ R) := by
  obtain ⟨Y, hY, hYm, he⟩ := Kyprianou.Ch03.levyCommonMeasurableVersionV1 P X hX
  obtain ⟨grid, hd⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  let B (m : ℕ) : Set Ω := ⋃ n : ℕ, {w | (m : ℝ) < |Y (min (grid n) T) w|}
  have hm (m : ℕ) : MeasurableSet (B m) := by
    apply MeasurableSet.iUnion
    intro n
    exact measurableSet_lt measurable_const (hYm _).abs
  have ha : Antitone B := by
    intro m k hmk w hw
    obtain ⟨n, hn⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨n, (show (m : ℝ) ≤ k from by exact_mod_cast hmk).trans_lt hn⟩
  have hn : ∀ᵐ w ∂P, w ∉ ⋂ m, B m := by
    filter_upwards [hY.cadlag_ae] with w hc
    obtain ⟨a, ha⟩ := Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun t => Y t w) hc 1 T
    obtain ⟨b, hb⟩ := Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun t => Y t w) hc (-1) T
    obtain ⟨m, hm⟩ := exists_nat_gt (max a b)
    intro hw
    obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hw m)
    have ht : min (grid n) T ∈ Icc 0 T := ⟨zero_le, min_le_right _ _⟩
    have h1 : Y (min (grid n) T) w ≤ a := by
      simpa using ha (show 1 * Y (min (grid n) T) w ∈ _ from ⟨_, ht, rfl⟩)
    have h2 : -Y (min (grid n) T) w ≤ b := by
      simpa using hb (show -1 * Y (min (grid n) T) w ∈ _ from ⟨_, ht, rfl⟩)
    exact (not_lt_of_ge ((abs_le.mpr ⟨by linarith [le_max_right a b], by linarith [le_max_left a b]⟩) :
      |Y (min (grid n) T) w| ≤ m)) hn
  have hz : P (⋂ m, B m) = 0 := by
    refine measure_mono_null (t := {w | ¬ w ∉ ⋂ m, B m}) ?_ (ae_iff.mp hn)
    intro w hw
    exact fun hnot => hnot hw
  have hi := ha.measure_iInter (μ := P) (fun m => (hm m).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩
  rw [hz] at hi
  obtain ⟨m, hm'⟩ := iInf_lt_iff.mp (hi ▸ hε)
  refine ⟨m, B m, by positivity, hm m, hm', ?_⟩
  filter_upwards [he, hY.cadlag_ae] with w hw hc hnot t ht
  have hsub : range (fun n => Y (min (grid n) T) w) ⊆ Icc (-(m : ℝ)) m := by
    rintro z ⟨n, rfl⟩
    apply abs_le.mp
    exact le_of_not_gt (fun h => hnot (mem_iUnion.mpr ⟨n, h⟩))
  have hz : Y t w ∈ closure (range (fun n => Y (min (grid n) T) w)) := by
    rw [← Kyprianou.Ch05.rightContinuousClampedDenseRangeV1
      (fun t => Y t w) grid hd T (fun t => (hc t).1)]
    exact subset_closure ⟨t, ht, rfl⟩
  rw [← hw t]
  exact abs_le.mpr (closure_minimal hsub isClosed_Icc hz)

