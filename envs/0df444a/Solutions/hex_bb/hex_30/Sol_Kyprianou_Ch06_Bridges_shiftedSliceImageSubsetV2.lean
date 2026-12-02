-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftedSliceImageSubsetV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:35:06.249863+00:00
-- url     : https://prove2.me/submissions/0f0c83d8-50be-4da4-80c3-a3aef199a565

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_ab.hex_f6.Thm_Kyprianou_Ch06_Bridges_priorTailSliceCoverV2
import Theorems.hex_13.hex_46.Thm_Kyprianou_Ch06_Bridges_middleSliceDisjointV2
import Theorems.hex_14.hex_12.Thm_Kyprianou_Ch06_Bridges_shiftedSliceBoundV2
import Theorems.hex_57.hex_9e.Thm_Kyprianou_Ch06_Bridges_sliceRestrictVanishV2
import Theorems.hex_c7.hex_46.Thm_Kyprianou_Ch06_Bridges_sliceCoverRestrictUnivV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ⊆
      {b : NNReal × ExcursionMarkV2 | b.1 ≤ t - s}) ∧
      (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ⊆
      {b : NNReal × ExcursionMarkV2 | b.1 ≤ t}) ∧
      MeasurableSet {b : NNReal × ExcursionMarkV2 | b.1 ≤ t - s}) := by
  have hCover := Kyprianou.Ch06.Bridges.priorTailSliceCoverV2 s t hle
  have hDisj := Kyprianou.Ch06.Bridges.middleSliceDisjointV2 s t hle
  have hBound := Kyprianou.Ch06.Bridges.shiftedSliceBoundV2 s t hle
  have hVanish := Kyprianou.Ch06.Bridges.sliceRestrictVanishV2 s t hle
  have hUniv := Kyprianou.Ch06.Bridges.sliceCoverRestrictUnivV2 s t hle
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  obtain ⟨hB1, hB2, hMeasMid, _⟩ := hBound
  have hMonoUse : ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    obtain ⟨hsub, _, _, _⟩ := hMono
    exact hsub
  have hSub1 : ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ⊆
      {b : NNReal × ExcursionMarkV2 | b.1 ≤ t - s}) := by
    rintro b ⟨a, ⟨hs, hat⟩, rfl⟩
    show (a.1 - s) ≤ t - s
    exact hB1 a hs hat
  have hSub2 : ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ⊆
      {b : NNReal × ExcursionMarkV2 | b.1 ≤ t}) := by
    rintro b ⟨a, ⟨hs, hat⟩, rfl⟩
    show (a.1 - s) ≤ t
    exact hB2 a hs hat
  have hMeas : MeasurableSet {b : NNReal × ExcursionMarkV2 | b.1 ≤ t - s} := by
    exact measurable_fst measurableSet_Iic
  exact ⟨hSub1, hSub2, hMeas⟩
