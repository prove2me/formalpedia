-- Prove2me | solution 1 for Kyprianou.Ch05.openHitAfterExtendedStopV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:30:58.056055+00:00
-- url     : https://prove2.me/submissions/2376105c-1395-4e8b-b3a6-a8362de46797

import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_78.hex_10.Thm_Kyprianou_Ch03_stoppingTimeOfStrictSublevelsRCV1
import Theorems.hex_47.hex_2d.Thm_Kyprianou_Ch03_completedNaturalMeasurableAEModV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_b6.hex_0c.Thm_Kyprianou_Ch03_delayedOpenHitRationalWitnessV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- After an extended stopping-time cutoff, the first entrance into an open set remains a stopping time. The strict sublevel is almost surely the union of rational observations at which the cutoff has occurred and the process lies in the open set. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hRC : F.IsRightContinuous)
    (a : Ω → WithTop ℝ≥0) (ha : IsStoppingTime F a)
    (U : Set ℝ) (hU : IsOpen U) :
    IsStoppingTime F (fun w => sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t : ℝ≥0 | a w ≤ (t : WithTop ℝ≥0) ∧ X t w ∈ U})) := by
  apply Kyprianou.Ch03.stoppingTimeOfStrictSublevelsRCV1 F hRC
  intro s
  let B : Set Ω := ⋃ q : ℚ, ⋃ (_ : Real.toNNReal q < s),
    {w | a w ≤ (Real.toNNReal q : WithTop ℝ≥0)} ∩ {w | X (Real.toNNReal q) w ∈ U}
  have hB : MeasurableSet[F s] B := by
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro hq
    apply F.mono hq.le
    exact (ha (Real.toNNReal q)).inter
      ((Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P X F hF _ ) hU.measurableSet)
  apply Kyprianou.Ch03.completedNaturalMeasurableAEModV1 P F X hF s _ B hB
  filter_upwards [hX.cadlag_ae] with w hw
  cases h : a w with
  | top =>
    have hn (t : ℝ≥0) : ¬ (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
      not_le_of_gt (WithTop.coe_lt_top t)
    have he : {t : ℝ≥0 | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
        X t w ∈ U} = ∅ := by
      ext t
      exact ⟨fun ht => (hn t ht.1).elim, fun ht => ht.elim⟩
    simp only [h, B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    rw [he, image_empty, sInf_empty]
    constructor
    · intro ht
      exact (not_top_lt ht).elim
    · rintro ⟨q, _, hq, _⟩
      exact (hn _ hq).elim
  | coe r =>
    simp only [h, WithTop.coe_le_coe, B, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, exists_prop]
    rw [Kyprianou.Ch03.delayedOpenHitRationalWitnessV1 X U hU r w (fun t => (hw t).1) s]
    tauto

