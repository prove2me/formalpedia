-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailMapRestrictSplitPosEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T23:04:25.253453+00:00
-- url     : https://prove2.me/submissions/89b4d24c-610a-4c77-8c9d-4b4381ee970b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_73.hex_15.Thm_Kyprianou_Ch06_Bridges_TailShiftMapMeasurableV2__731543
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_45.hex_27.Thm_Kyprianou_Ch06_Bridges_tailShiftPosV2
import Theorems.hex_b9.hex_cb.Thm_Kyprianou_Ch06_Bridges_tailMapRestrictInterEqV2
import Theorems.hex_4d.hex_9f.Thm_Kyprianou_Ch06_Bridges_tailMapRestrictUnionZeroFiberEqV2
import Theorems.hex_19.hex_5a.Thm_Kyprianou_Ch06_Bridges_tailShiftTailSubsetPosFiberV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → ((((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) T) = (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) (T ∩ {b : NNReal × ExcursionMarkV2 | 0 < b.1}))) := by
  intro hTm
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hGen := Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2 (ExcursionMarkV2) s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hPosPt := Kyprianou.Ch06.Bridges.tailShiftPosV2
  have hMapInter := Kyprianou.Ch06.Bridges.tailMapRestrictInterEqV2
  have hPosFib := Kyprianou.Ch06.Bridges.tailShiftTailSubsetPosFiberV2 s
  obtain ⟨hMeasShift, hAddInv, hPosTail, hBounds⟩ := hGen
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hPosMeas : MeasurableSet {b : NNReal × ExcursionMarkV2 | 0 < b.1} := measurable_fst measurableSet_Ioi
  have hSplit : (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (T ∩ {b : NNReal × ExcursionMarkV2 | 0 < b.1}) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hT, hTail⟩
      exact ⟨⟨hT, hPosPt s a hTail⟩, hTail⟩
    · rintro ⟨⟨hT, hP⟩, hTail⟩
      exact ⟨hT, hTail⟩
  have hMapT := hMapInter mu s T hTm
  have hMapTP := hMapInter mu s (T ∩ {b : NNReal × ExcursionMarkV2 | 0 < b.1}) (hTm.inter hPosMeas)
  rw [hMapT, hSplit]
  exact hMapTP.symm
