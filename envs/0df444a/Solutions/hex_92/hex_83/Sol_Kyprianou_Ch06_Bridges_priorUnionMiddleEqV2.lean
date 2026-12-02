-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorUnionMiddleEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:43:15.369383+00:00
-- url     : https://prove2.me/submissions/cfd61793-8e26-4cf1-a94d-bda38878b376

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_ab.hex_f6.Thm_Kyprianou_Ch06_Bridges_priorTailSliceCoverV2
import Theorems.hex_13.hex_46.Thm_Kyprianou_Ch06_Bridges_middleSliceDisjointV2
import Theorems.hex_14.hex_12.Thm_Kyprianou_Ch06_Bridges_shiftedSliceBoundV2
import Theorems.hex_f4.hex_63.Thm_Kyprianou_Ch06_Bridges_shiftInjOnMiddleV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    (({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} =
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ t}) ∧
      (MeasurableSet ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
        {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t}) ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ t})) := by
  have hCover := Kyprianou.Ch06.Bridges.priorTailSliceCoverV2 s t hle
  have hDisj := Kyprianou.Ch06.Bridges.middleSliceDisjointV2 s t hle
  have hBound := Kyprianou.Ch06.Bridges.shiftedSliceBoundV2 s t hle
  have hInj := Kyprianou.Ch06.Bridges.shiftInjOnMiddleV2 s t hle
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  obtain ⟨hMeasS, hMeasMid, hMeasTail, _, _⟩ := hCover
  have hMeasT : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ t} := by
    exact measurable_fst measurableSet_Iic
  obtain ⟨hD1, _, _⟩ := hDisj
  obtain ⟨_, _, _, hShiftMeas⟩ := hBound
  have hEq : (({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t}) =
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ t}) := by
    ext a
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    intro h
    rcases h with hle1 | ⟨_, hle2⟩
    exact le_trans hle1 hle
    exact hle2
    intro hle1
    by_cases h1 : a.1 ≤ s
    exact Or.inl h1
    exact Or.inr ⟨lt_of_not_ge h1, hle1⟩
  have hMeasU : MeasurableSet ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t}) := by
    exact hMeasS.union hMeasMid
  exact ⟨hEq, hMeasU, hMeasT⟩
