-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftInjOnTailV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:57:53.309941+00:00
-- url     : https://prove2.me/submissions/dc74a6b1-52cd-4750-ab6d-62bd4ebd5c2c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_22.hex_d2.Thm_Kyprianou_Ch06_Bridges_shiftTailStrictBoundV2
import Theorems.hex_f8.hex_7a.Thm_Kyprianou_Ch06_Bridges_shiftTailImageSubsetV2
import Theorems.hex_08.hex_d2.Thm_Kyprianou_Ch06_Bridges_shiftCollapsePriorV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    ((∀ a b : NNReal × ExcursionMarkV2, t < a.1 → t < b.1 →
      (a.1 - s, a.2) = (b.1 - s, b.2) → a = b) ∧
      (MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)))) := by
  have hTailBnd := Kyprianou.Ch06.Bridges.shiftTailStrictBoundV2 s t hle
  have hTailImg := Kyprianou.Ch06.Bridges.shiftTailImageSubsetV2 s t hle
  have hCollapse := Kyprianou.Ch06.Bridges.shiftCollapsePriorV2 s t hle
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  obtain ⟨hB, hMeasTail, hShiftMeas⟩ := hTailBnd
  obtain ⟨hSubImg, hMeasImg, _⟩ := hTailImg
  obtain ⟨hCol, hSubP, hMeasS⟩ := hCollapse
  have hSub : ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    obtain ⟨hsub, _, _, _⟩ := hMono
    exact hsub
  have hInj : ∀ a b : NNReal × ExcursionMarkV2, t < a.1 → t < b.1 →
      (a.1 - s, a.2) = (b.1 - s, b.2) → a = b := by
    intro a b hta htb heq
    have hpair : (a.1 - s = b.1 - s ∧ a.2 = b.2) := by
      exact (Prod.mk.injEq _ _ _ _).mp heq
    obtain ⟨h1, h2⟩ := hpair
    have hsa : s ≤ a.1 := le_of_lt (hSub hta)
    have hsb : s ≤ b.1 := le_of_lt (hSub htb)
    have hfst : a.1 = b.1 := by
      have e1 : (a.1 - s) + s = a.1 := tsub_add_cancel_of_le hsa
      have e2 : (b.1 - s) + s = b.1 := tsub_add_cancel_of_le hsb
      rw [h1] at e1
      rw [e1] at e2
      exact e2
    have hpair2 : (a.1, a.2) = (b.1, b.2) := by
      rw [hfst, h2]
    exact Prod.mk.injEq a.1 a.2 b.1 b.2 ▸ hpair2
  exact ⟨hInj, hMeasTail, hShiftMeas⟩
