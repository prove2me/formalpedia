-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailMapUnionEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T20:38:51.300253+00:00
-- url     : https://prove2.me/submissions/d3fcc9dd-2a15-4f02-9712-8ec8a89a6dfc

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_8a.hex_75.Thm_Kyprianou_Ch06_Bridges_tailMapApplyEqV2
import Theorems.hex_b9.hex_cb.Thm_Kyprianou_Ch06_Bridges_tailMapRestrictInterEqV2
import Theorems.hex_89.hex_28.Thm_Kyprianou_Ch06_Bridges_tailMapInterEqV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (S T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → MeasurableSet T → (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) (S ∪ T) = mu (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S ∪ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1})) := by
  intro hS hT
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hMapApply := Kyprianou.Ch06.Bridges.tailMapApplyEqV2 mu s (S ∪ T) (hS.union hT)
  have hInterEq := Kyprianou.Ch06.Bridges.tailMapRestrictInterEqV2 mu s (S ∪ T) (hS.union hT)
  have hUnionPrev := Kyprianou.Ch06.Bridges.tailMapInterEqV2 mu s S T hS hT
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hProj.2.2
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTailLt
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPriorLe
  have hUnionUse : {a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = Set.univ := hUnionTail
  have hPriorInter : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅ := hInterEmpty
  have hLifeUse : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hLifeMeas
  have hDepthUse : Measurable Kyprianou.Ch06.excursionDepthV2 := hDepthMeas
  have hTermUse : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hTermMeas
  have hPreEq : ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (S ∪ T)) = ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S ∪ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) := Set.preimage_union
  have hSetEq : ((((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (S ∪ T))) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) = ((((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S ∪ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T)) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := by rw [hPreEq]
  exact hSetEq ▸ hInterEq
