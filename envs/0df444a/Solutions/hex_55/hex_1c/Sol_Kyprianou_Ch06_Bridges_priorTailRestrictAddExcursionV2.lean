-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailRestrictAddExcursionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T19:11:18.294413+00:00
-- url     : https://prove2.me/submissions/abbbb698-c9be-4463-a94f-da2d5a4fb769

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_dd.hex_bb.Thm_Kyprianou_Ch06_Bridges_shiftPriorImageZeroV2
import Theorems.hex_f8.hex_7a.Thm_Kyprianou_Ch06_Bridges_shiftTailImageSubsetV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1}) =
      mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} + mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := by
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hPriorZero := Kyprianou.Ch06.Bridges.shiftPriorImageZeroV2 s s (le_refl s)
  have hTailSub := Kyprianou.Ch06.Bridges.shiftTailImageSubsetV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  obtain ⟨hMeasPriorZero, hMeasShiftPrior⟩ := hPriorZero.2
  obtain ⟨hMeasTailGt, hMeasShiftTail⟩ := hTailSub.2
  have hLifeMeas := hProj.1
  have hDepthMeas := hProj.2.1
  have hTermMeas := hProj.2.2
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
  have hInterEmpty : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅ := by
    apply Set.eq_empty_of_subset_empty
    intro a ha
    obtain ⟨hle, hlt⟩ := ha
    have hle_prime : a.1 ≤ s := hle
    have hlt_prime : s < a.1 := hlt
    exact absurd hlt_prime (not_lt_of_ge hle_prime)
  have hDisj : Disjoint ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ({a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    exact hInterEmpty
  have hAdd := Measure.restrict_union (μ := mu) hDisj hMeasTail
  exact hAdd
