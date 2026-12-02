-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailAddEqUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T19:18:44.299042+00:00
-- url     : https://prove2.me/submissions/2cfad5c1-5120-401c-88bb-1187f8431560

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_dd.hex_bb.Thm_Kyprianou_Ch06_Bridges_shiftPriorImageZeroV2
import Theorems.hex_f8.hex_7a.Thm_Kyprianou_Ch06_Bridges_shiftTailImageSubsetV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_55.hex_1c.Thm_Kyprianou_Ch06_Bridges_priorTailRestrictAddExcursionV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} + mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu := by
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hPriorZero := Kyprianou.Ch06.Bridges.shiftPriorImageZeroV2 s s (le_refl s)
  have hTailSub := Kyprianou.Ch06.Bridges.shiftTailImageSubsetV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hAdd := Kyprianou.Ch06.Bridges.priorTailRestrictAddExcursionV2 mu s
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  obtain ⟨hMeasPriorZero, hMeasShiftPrior⟩ := hPriorZero.2
  obtain ⟨hMeasTailGt, hMeasShiftTail⟩ := hTailSub.2
  have hLifeMeas := hProj.1
  have hDepthMeas := hProj.2.1
  have hTermMeas := hProj.2.2
  have hUnionEq : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := hCover.1
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPriorLe
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTailLt
  have hShiftPriorMeas : Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)) := hMeasShiftPrior
  have hShiftTailMeas : Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)) := hMeasShiftTail
  have hLifeMeasUse : Measurable excursionLifetimeV2 := hLifeMeas
  have hDepthMeasUse : Measurable excursionDepthV2 := hDepthMeas
  have hTermMeasUse : Measurable excursionTerminalHeightV2 := hTermMeas
  have hPriorZeroSub := hPriorZero.1
  have hTailSubUse := hTailSub.1
  have hMonoPriorUse : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hSubPriorMono
  have hMonoTailUse : {a : NNReal × ExcursionMarkV2 | s < a.1} ⊆ {a : NNReal × ExcursionMarkV2 | s < a.1} := hSubTailMono
  have hCoverMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hCover.2.1
  have hCoverMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hCover.2.2
  have hUnivRestrict : mu.restrict (Set.univ : Set (NNReal × ExcursionMarkV2)) = mu := by simp
  have hRewrite : mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1}) = mu := by
    rw [hUnionEq]
    exact hUnivRestrict
  have hSumEq : mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} + mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1}) := hAdd.symm
  exact hSumEq.trans hRewrite
