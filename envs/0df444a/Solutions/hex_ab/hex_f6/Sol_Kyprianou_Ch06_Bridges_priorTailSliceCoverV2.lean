-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailSliceCoverV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:20:40.808159+00:00
-- url     : https://prove2.me/submissions/6e0ab7bb-1333-4ef9-bb01-bae4f90d7453

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_cc.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftPairLifetimeMeasurableV2
import Theorems.hex_08.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointExcursionV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_fe.hex_43.Thm_Kyprianou_Ch06_Bridges_tailShiftStrictMonoV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} ∧
      ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
        {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
        {a : NNReal × ExcursionMarkV2 | t < a.1} = Set.univ) ∧
      (({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩
        {a : NNReal × ExcursionMarkV2 | t < a.1}) = ∅) := by
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hMeasS : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := by
    exact measurable_fst measurableSet_Iic
  have hMeasT : MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} := by
    exact measurable_fst measurableSet_Ioi
  have hMeasMid : MeasurableSet
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} := by
    have h1 : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := by
      exact measurable_fst measurableSet_Ioi
    have h2 : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ t} := by
      exact measurable_fst measurableSet_Iic
    exact h1.inter h2
  have hCover : ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
      {a : NNReal × ExcursionMarkV2 | t < a.1} = Set.univ) := by
    ext a
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h1 : a.1 ≤ s
    exact Or.inl (Or.inl h1)
    by_cases h2 : a.1 ≤ t
    exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
    exact Or.inr (lt_of_not_ge h2)
  have hDisj : (({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩
      {a : NNReal × ExcursionMarkV2 | t < a.1}) = ∅) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hle1 hlt
    exact absurd (lt_of_le_of_lt (le_trans hle1 hle) hlt) (lt_irrefl _)
  have hShiftPair := Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2 s
  have hShiftMeas : Measurable (fun c : NNReal × ExcursionMarkV2 =>
      (c.1 - s, c.2)) := by
    obtain ⟨hm, _⟩ := hShiftPair
    exact hm
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hStrict := Kyprianou.Ch06.Bridges.tailShiftStrictMonoV2
  exact ⟨hMeasS, hMeasMid, hMeasT, hCover, hDisj⟩
