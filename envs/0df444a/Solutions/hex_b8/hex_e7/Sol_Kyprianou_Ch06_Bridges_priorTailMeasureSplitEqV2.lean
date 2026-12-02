-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailMeasureSplitEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T20:56:47.125445+00:00
-- url     : https://prove2.me/submissions/1e859207-a209-489c-8633-64894295a1c1

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_9b.hex_5a.Thm_Kyprianou_Ch06_Bridges_priorMapUnionEqV2
import Theorems.hex_9b.hex_b8.Thm_Kyprianou_Ch06_Bridges_priorMapDiffEqV2
import Theorems.hex_04.hex_ab.Thm_Kyprianou_Ch06_Bridges_priorMapInterEqV2
import Theorems.hex_23.hex_3d.Thm_Kyprianou_Ch06_Bridges_priorMapComplEqV2
import Theorems.hex_0d.hex_06.Thm_Kyprianou_Ch06_Bridges_tailMapComplEqV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (S : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → (mu S = mu (S ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) + mu (S ∩ {a : NNReal × ExcursionMarkV2 | s < a.1})) := by
  intro hS
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hPriorUnion := Kyprianou.Ch06.Bridges.priorMapUnionEqV2 mu s S S hS hS
  have hPriorDiff := Kyprianou.Ch06.Bridges.priorMapDiffEqV2 mu s S S hS hS
  have hPriorInter := Kyprianou.Ch06.Bridges.priorMapInterEqV2 mu s S S hS hS
  have hPriorCompl := Kyprianou.Ch06.Bridges.priorMapComplEqV2 mu s S hS
  have hTailCompl := Kyprianou.Ch06.Bridges.tailMapComplEqV2 mu s S hS
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTailLt
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPriorLe
  have hUnionUse : {a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = Set.univ := hUnionTail
  have hDisjST : Disjoint (S ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (S ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := Disjoint.mono Set.inter_subset_right Set.inter_subset_right hDisj
  have hSplit : (S ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∪ (S ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) = S := by rw [← Set.inter_union_distrib_left, Set.union_comm {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} _, hUnionUse, Set.inter_univ]
  have hMeasInter : MeasurableSet (S ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := hS.inter hMeasPrior
  have hMeasTailInter : MeasurableSet (S ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := hS.inter hMeasTail
  have hMu := measure_union (μ := mu) hDisjST hMeasTailInter
  rw [hSplit] at hMu
  exact hMu
