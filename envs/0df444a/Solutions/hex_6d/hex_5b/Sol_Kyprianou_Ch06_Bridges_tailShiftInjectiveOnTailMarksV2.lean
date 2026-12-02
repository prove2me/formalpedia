-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftInjectiveOnTailMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:54:50.026039+00:00
-- url     : https://prove2.me/submissions/3a6e4a5d-9094-4653-93d2-0b3eae8243bd

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (s : NNReal) :
    Set.InjOn (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) {a | s < a.1} := by
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq] at ha hb
  simp only at hab
  obtain ⟨h1, h2⟩ := Prod.mk.inj hab
  have ha_le : s ≤ a.1 := le_of_lt ha
  have hb_le : s ≤ b.1 := le_of_lt hb
  have ha_eq : (a.1 - s) + s = a.1 := tsub_add_cancel_of_le ha_le
  have hb_eq : (b.1 - s) + s = b.1 := tsub_add_cancel_of_le hb_le
  have hfst : a.1 = b.1 := by
    calc a.1 = (a.1 - s) + s := ha_eq.symm
    _ = (b.1 - s) + s := by rw [h1]
    _ = b.1 := hb_eq
  have hsnd : a.2 = b.2 := h2
  exact Prod.ext hfst hsnd
