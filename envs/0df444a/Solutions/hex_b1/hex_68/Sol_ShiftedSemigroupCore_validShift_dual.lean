-- Prove2me | solution 1 for ShiftedSemigroupCore.validShift_dual
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:56:49.333874+00:00
-- url     : https://prove2.me/submissions/509d0488-b2b9-4ea2-862f-a305477f6a8e

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution {A : Nat → Prop} {c : Nat} (hV : ValidShift A c) :
    ValidShift (dualPred A c) c where
  hc_pos := hV.hc_pos
  hc_mem := Or.inl rfl
  hbound := by
    intro a ha
    cases ha with
    | inl h => subst h; exact ⟨hV.hc_pos, Nat.le_refl _⟩
    | inr h => exact ⟨h.1, Nat.le_of_lt h.2.1⟩
