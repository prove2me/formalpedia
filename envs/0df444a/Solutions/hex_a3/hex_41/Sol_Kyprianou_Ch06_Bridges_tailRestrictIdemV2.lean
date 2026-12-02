-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailRestrictIdemV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T19:25:54.905635+00:00
-- url     : https://prove2.me/submissions/ce242712-1015-4253-9b01-71e8d793bca0

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_55.hex_1c.Thm_Kyprianou_Ch06_Bridges_priorTailRestrictAddExcursionV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_ab.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailAddEqUnivV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := by
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTailLt
  have hMeasTailAlias : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTail
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPriorLe
  have hMeasPriorAlias : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPrior
  have hInterSelf : {a : NNReal × ExcursionMarkV2 | s < a.1} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = {a : NNReal × ExcursionMarkV2 | s < a.1} := Set.inter_self _
  have hRestrictEq : (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu.restrict ({a : NNReal × ExcursionMarkV2 | s < a.1} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) :=
    Measure.restrict_restrict hMeasTail
  have hSelfAlias : (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu.restrict ({a : NNReal × ExcursionMarkV2 | s < a.1} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := hRestrictEq
  have hAdd := Kyprianou.Ch06.Bridges.priorTailRestrictAddExcursionV2 mu s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hUnivAdd := Kyprianou.Ch06.Bridges.priorTailAddEqUnivV2 mu s
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hLifeMeas := hProj.1
  have hDepthMeas := hProj.2.1
  have hTermMeas := hProj.2.2
  have hLifeUse : Measurable excursionLifetimeV2 := hLifeMeas
  have hDepthUse : Measurable excursionDepthV2 := hDepthMeas
  have hTermUse : Measurable excursionTerminalHeightV2 := hTermMeas
  have hLifeAlias : Measurable excursionLifetimeV2 := hLifeUse
  have hDepthAlias : Measurable excursionDepthV2 := hDepthUse
  have hTermAlias : Measurable excursionTerminalHeightV2 := hTermUse
  have hSubTailRefl : {a : NNReal × ExcursionMarkV2 | s < a.1} ⊆ {a : NNReal × ExcursionMarkV2 | s < a.1} := hSubTailMono
  have hSubPriorRefl : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hSubPriorMono
  have hCoverMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hCover.2.2
  have hCoverMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hCover.2.1
  have hCongInter : mu.restrict ({a : NNReal × ExcursionMarkV2 | s < a.1} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) = mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := by
    rw [hInterSelf]
  have hTrans : (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} :=
    hSelfAlias.trans hCongInter
  have hTransAlias : (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := hTrans
  have hSym : mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := hTransAlias.symm
  have hFinalAlias : (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := hSym.symm
  have hFinalUse : (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := hFinalAlias
  exact hFinalUse
