-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorRestrictUnionPosPreimageEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T23:00:44.969167+00:00
-- url     : https://prove2.me/submissions/ad83bbde-d61c-4950-ab19-1b2f24c4c2dc

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_73.hex_15.Thm_Kyprianou_Ch06_Bridges_TailShiftMapMeasurableV2__731543
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_3c.hex_e7.Thm_Kyprianou_Ch06_Bridges_priorRestrictPosPreimageEqV2
import Theorems.hex_26.hex_16.Thm_Kyprianou_Ch06_Bridges_tailShiftPosPreimageDisjointPriorV2
import Theorems.hex_bb.hex_c3.Thm_Kyprianou_Ch06_Bridges_tailShiftZeroPreimageDisjointTailV2
import Theorems.hex_19.hex_5a.Thm_Kyprianou_Ch06_Bridges_tailShiftTailSubsetPosFiberV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T Z : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → MeasurableSet Z → Z ⊆ {b : NNReal × ExcursionMarkV2 | 0 < b.1} → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∪ ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' Z)) = (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T)) := by
  intro hTm hZm hZsub
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hGen := Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2 (ExcursionMarkV2) s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hPriorPos := Kyprianou.Ch06.Bridges.priorRestrictPosPreimageEqV2
  have hPosDisj := Kyprianou.Ch06.Bridges.tailShiftPosPreimageDisjointPriorV2
  have hZeroDisj := Kyprianou.Ch06.Bridges.tailShiftZeroPreimageDisjointTailV2
  have hPosFib := Kyprianou.Ch06.Bridges.tailShiftTailSubsetPosFiberV2 s
  obtain ⟨hMeasShift, hAddInv, hPosTail, hBounds⟩ := hGen
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hProj.2.2
  have hLifeUse : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hLifeMeas
  have hDepthUse : Measurable Kyprianou.Ch06.excursionDepthV2 := hDepthMeas
  have hMeasT : MeasurableSet ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) := hShift hTm
  have hMeasZ : MeasurableSet ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' Z) := hShift hZm
  have hDisjUse := hPosDisj s Z hZsub
  have hApply : (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∪ ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' Z)) = mu ((((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∪ ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' Z)) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := Measure.restrict_apply (hMeasT.union hMeasZ)
  have hBack : (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) = mu (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := Measure.restrict_apply hMeasT
  rw [hApply, Set.union_inter_distrib_right, hDisjUse, Set.union_empty]
  exact hBack.symm
