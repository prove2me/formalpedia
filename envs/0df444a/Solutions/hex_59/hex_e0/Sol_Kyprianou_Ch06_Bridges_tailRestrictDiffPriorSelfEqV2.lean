-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailRestrictDiffPriorSelfEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T22:33:47.573327+00:00
-- url     : https://prove2.me/submissions/2ed576cb-d174-4618-9b2d-403e054bf7ac

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_b5.hex_dc.Thm_Kyprianou_Ch06_Bridges_tailRestrictDiffEqV2
import Theorems.hex_d5.hex_49.Thm_Kyprianou_Ch06_Bridges_tailRestrictComplEqV2
import Theorems.hex_6f.hex_40.Thm_Kyprianou_Ch06_Bridges_tailRestrictPriorSetEqV2
import Theorems.hex_ad.hex_6a.Thm_Kyprianou_Ch06_Bridges_tailRestrictUnionPriorSelfEqV2
import Theorems.hex_d3.hex_78.Thm_Kyprianou_Ch06_Bridges_tailRestrictUnionPriorUnionSelfEqV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) (A \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) A) := by
  intro hA
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hDiffTail := Kyprianou.Ch06.Bridges.tailRestrictDiffEqV2
  have hComplTail := Kyprianou.Ch06.Bridges.tailRestrictComplEqV2
  have hZeroTail := Kyprianou.Ch06.Bridges.tailRestrictPriorSetEqV2 mu s
  have hAbsorb := Kyprianou.Ch06.Bridges.tailRestrictUnionPriorSelfEqV2 mu s A hA
  have hTernary := Kyprianou.Ch06.Bridges.tailRestrictUnionPriorUnionSelfEqV2 mu s A A hA hA
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hProj.2.2
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTailLt
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPriorLe
  have hEmptyUse : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅ := hInterEmpty
  have hLifeUse : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hLifeMeas
  have hDepthUse : Measurable Kyprianou.Ch06.excursionDepthV2 := hDepthMeas
  have hTermUse : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hTermMeas
  have hDistrib : (A \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = (A ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) \ ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := by ext a; simp
  have hApply : (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) (A \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = mu ((A \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := Measure.restrict_apply (hA.diff hMeasPrior)
  rw [hApply, hDistrib, hEmptyUse, Set.sdiff_empty]
  exact (Measure.restrict_apply hA).symm
