-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.sliceRestrictVanishV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:29:29.765105+00:00
-- url     : https://prove2.me/submissions/e09af4e5-f963-4791-918b-506c9c837efc

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointExcursionV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_ab.hex_f6.Thm_Kyprianou_Ch06_Bridges_priorTailSliceCoverV2
import Theorems.hex_13.hex_46.Thm_Kyprianou_Ch06_Bridges_middleSliceDisjointV2
import Theorems.hex_14.hex_12.Thm_Kyprianou_Ch06_Bridges_shiftedSliceBoundV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t)
    (mu : Measure (NNReal × ExcursionMarkV2)) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} = 0) ∧
      (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t}).restrict
        {a : NNReal × ExcursionMarkV2 | t < a.1} = 0) ∧
      ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict
        {a : NNReal × ExcursionMarkV2 | t < a.1} = 0)) := by
  have hCover := Kyprianou.Ch06.Bridges.priorTailSliceCoverV2 s t hle
  have hDisj := Kyprianou.Ch06.Bridges.middleSliceDisjointV2 s t hle
  have hBound := Kyprianou.Ch06.Bridges.shiftedSliceBoundV2 s t hle
  have hOldDisj := Kyprianou.Ch06.Bridges.priorTailDisjointExcursionV2
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  obtain ⟨hMeasS, hMeasMid, hMeasT, _, hOuterEmpty⟩ := hCover
  obtain ⟨hDMid1, hDMid2, _⟩ := hDisj
  obtain ⟨_, _, _, hShiftMeas⟩ := hBound
  have hMonoUse : ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    obtain ⟨hsub, _, _, _⟩ := hMono
    exact hsub
  have hOldUse := hOldDisj mu s
  have hLeft : ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} = 0) := by
    rw [Measure.restrict_restrict hMeasMid, Set.inter_comm, hDMid1,
      Measure.restrict_empty]
  have hRight : ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t}).restrict
      {a : NNReal × ExcursionMarkV2 | t < a.1} = 0) := by
    rw [Measure.restrict_restrict hMeasT, Set.inter_comm, hDMid2,
      Measure.restrict_empty]
  have hOuter : ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict
      {a : NNReal × ExcursionMarkV2 | t < a.1} = 0) := by
    rw [Measure.restrict_restrict hMeasT, Set.inter_comm, hOuterEmpty,
      Measure.restrict_empty]
  exact ⟨hLeft, hRight, hOuter⟩
