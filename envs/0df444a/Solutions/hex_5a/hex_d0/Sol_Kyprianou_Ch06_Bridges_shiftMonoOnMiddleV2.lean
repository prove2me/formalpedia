-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftMonoOnMiddleV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:37:54.93721+00:00
-- url     : https://prove2.me/submissions/6e2806f0-8c24-4421-887c-f552f1ba945d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_ab.hex_f6.Thm_Kyprianou_Ch06_Bridges_priorTailSliceCoverV2
import Theorems.hex_13.hex_46.Thm_Kyprianou_Ch06_Bridges_middleSliceDisjointV2
import Theorems.hex_14.hex_12.Thm_Kyprianou_Ch06_Bridges_shiftedSliceBoundV2
import Theorems.hex_bb.hex_30.Thm_Kyprianou_Ch06_Bridges_shiftedSliceImageSubsetV2
import Theorems.hex_fe.hex_43.Thm_Kyprianou_Ch06_Bridges_tailShiftStrictMonoV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    (∀ a b : NNReal × ExcursionMarkV2, s < a.1 → a.1 ≤ t →
      s < b.1 → b.1 ≤ t → a.1 < b.1 → a.1 - s < b.1 - s) ∧
      (MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2))) := by
  have hCover := Kyprianou.Ch06.Bridges.priorTailSliceCoverV2 s t hle
  have hDisj := Kyprianou.Ch06.Bridges.middleSliceDisjointV2 s t hle
  have hBound := Kyprianou.Ch06.Bridges.shiftedSliceBoundV2 s t hle
  have hImage := Kyprianou.Ch06.Bridges.shiftedSliceImageSubsetV2 s t hle
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hStrictAll := Kyprianou.Ch06.Bridges.tailShiftStrictMonoV2
  obtain ⟨hB1, hB2, hMeasMid, hShiftMeas⟩ := hBound
  obtain ⟨hIm1, hIm2, hImMeas⟩ := hImage
  obtain ⟨hD1, hD2, hD3⟩ := hDisj
  have hBUse1 : ∀ a : NNReal × ExcursionMarkV2,
      s < a.1 → a.1 ≤ t → a.1 - s ≤ t - s := by
    intro a hs hat
    exact hB1 a hs hat
  have hBUse2 : ∀ a : NNReal × ExcursionMarkV2,
      s < a.1 → a.1 ≤ t → a.1 - s ≤ t := by
    intro a hs hat
    exact hB2 a hs hat
  have hMonoMid : ∀ a b : NNReal × ExcursionMarkV2, s < a.1 → a.1 ≤ t →
      s < b.1 → b.1 ≤ t → a.1 < b.1 → a.1 - s < b.1 - s := by
    intro a b hsa _ hsb _ hab
    exact hStrictAll s a b hsa hab
  have hMonoSub : ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    obtain ⟨hsub, _, _, _⟩ := hMono
    exact hsub
  exact ⟨hMonoMid, hMeasMid, hShiftMeas⟩
