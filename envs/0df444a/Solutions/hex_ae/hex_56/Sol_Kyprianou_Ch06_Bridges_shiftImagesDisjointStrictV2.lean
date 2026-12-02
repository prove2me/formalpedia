-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftImagesDisjointStrictV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T19:07:07.725053+00:00
-- url     : https://prove2.me/submissions/04131d99-a72d-4156-b50b-41f40b9bddad

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_dd.hex_bb.Thm_Kyprianou_Ch06_Bridges_shiftPriorImageZeroV2
import Theorems.hex_f8.hex_7a.Thm_Kyprianou_Ch06_Bridges_shiftTailImageSubsetV2
import Theorems.hex_22.hex_d2.Thm_Kyprianou_Ch06_Bridges_shiftTailStrictBoundV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hlt : s < t) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) '' {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) '' {a : NNReal × ExcursionMarkV2 | t < a.1} = ∅) ∧
      (MeasurableSet {b : NNReal × ExcursionMarkV2 | b.1 = 0} ∧ MeasurableSet {b : NNReal × ExcursionMarkV2 | t - s < b.1}) := by
  have hle : s ≤ t := le_of_lt hlt
  have hPrior := Kyprianou.Ch06.Bridges.shiftPriorImageZeroV2 s t hle
  have hTailImg := Kyprianou.Ch06.Bridges.shiftTailImageSubsetV2 s t hle
  have hTailBnd := Kyprianou.Ch06.Bridges.shiftTailStrictBoundV2 s t hle
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  obtain ⟨hSubZero, hMeasZero, hMeasShiftPrior⟩ := hPrior
  obtain ⟨hSubTail, hMeasTailGt, hMeasShiftTail⟩ := hTailImg
  have hBndAll := hTailBnd.1
  have hMonoTailSub := hMono.1
  have hLifeMeas := hProj.1
  have hPos : 0 < t - s := tsub_pos_of_lt hlt
  have hMonoUse : {a : NNReal × ExcursionMarkV2 | t < a.1} ⊆ {a : NNReal × ExcursionMarkV2 | s < a.1} := hMonoTailSub
  have hBndEx : ∀ a : NNReal × ExcursionMarkV2, t < a.1 → t - s < a.1 - s := fun a ha => (hBndAll a ha).2.1
  have hShiftMeas : Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)) := hMeasShiftPrior
  have hShiftMeasTail : Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)) := hMeasShiftTail
  have hLifeMeasUse : Measurable excursionLifetimeV2 := hLifeMeas
  have hPosUse : 0 < t - s := hPos
  have hZeroTail : ({b : NNReal × ExcursionMarkV2 | b.1 = 0} ∩ {b : NNReal × ExcursionMarkV2 | t - s < b.1} = ∅) := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h0 hgt
    rw [h0] at hgt
    exact absurd hgt (not_lt_of_ge hPos.le)
  have hDisj : ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) '' {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) '' {a : NNReal × ExcursionMarkV2 | t < a.1} = ∅) := by
    apply Set.eq_empty_of_subset_empty
    intro b hb
    obtain ⟨hb0, hbT⟩ := hb
    have hb0' : b ∈ ({b : NNReal × ExcursionMarkV2 | b.1 = 0} ∩ {b : NNReal × ExcursionMarkV2 | t - s < b.1}) := ⟨hSubZero hb0, hSubTail hbT⟩
    rw [hZeroTail] at hb0'
    exact hb0'
  exact ⟨hDisj, hMeasZero, hMeasTailGt⟩
