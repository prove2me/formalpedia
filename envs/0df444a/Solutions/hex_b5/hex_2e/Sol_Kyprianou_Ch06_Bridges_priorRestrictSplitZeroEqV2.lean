-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorRestrictSplitZeroEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T23:05:13.062697+00:00
-- url     : https://prove2.me/submissions/5a4b2a73-c488-436a-a476-faf93217553e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_73.hex_15.Thm_Kyprianou_Ch06_Bridges_TailShiftMapMeasurableV2__731543
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_23.hex_13.Thm_Kyprianou_Ch06_Bridges_tailShiftPriorSubsetZeroFiberV2
import Theorems.hex_6d.hex_ec.Thm_Kyprianou_Ch06_Bridges_priorRestrictUnionPosPreimageEqV2
import Theorems.hex_26.hex_16.Thm_Kyprianou_Ch06_Bridges_tailShiftPosPreimageDisjointPriorV2
import Theorems.hex_bb.hex_c3.Thm_Kyprianou_Ch06_Bridges_tailShiftZeroPreimageDisjointTailV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) = (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (T ∩ {b : NNReal × ExcursionMarkV2 | b.1 = 0}))) := by
  intro hTm
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hGen := Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2 (ExcursionMarkV2) s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hZeroFib := Kyprianou.Ch06.Bridges.tailShiftPriorSubsetZeroFiberV2 s
  obtain ⟨hMeasShift, hAddInv, hPosTail, hBounds⟩ := hGen
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hZeroMeas : MeasurableSet {b : NNReal × ExcursionMarkV2 | b.1 = 0} := measurable_fst (MeasurableSet.singleton 0)
  have hSplit : (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (T ∩ {b : NNReal × ExcursionMarkV2 | b.1 = 0}) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hT, hPrior⟩
      exact ⟨⟨hT, hZeroFib hPrior⟩, hPrior⟩
    · rintro ⟨⟨hT, hZ⟩, hPrior⟩
      exact ⟨hT, hPrior⟩
  have hMeasPre : MeasurableSet ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) := hShift hTm
  have hMeasPreZ : MeasurableSet ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (T ∩ {b : NNReal × ExcursionMarkV2 | b.1 = 0})) := hShift (hTm.inter hZeroMeas)
  have hApply : (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) = mu (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := Measure.restrict_apply hMeasPre
  have hBack : (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (T ∩ {b : NNReal × ExcursionMarkV2 | b.1 = 0})) = mu (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (T ∩ {b : NNReal × ExcursionMarkV2 | b.1 = 0})) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := Measure.restrict_apply hMeasPreZ
  rw [hApply, hSplit]
  exact hBack.symm
