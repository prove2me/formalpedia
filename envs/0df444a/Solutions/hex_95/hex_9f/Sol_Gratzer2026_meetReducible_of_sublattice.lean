-- Prove2me | solution 1 for Gratzer2026.meetReducible_of_sublattice
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:12.072024+00:00
-- url     : https://prove2.me/submissions/3b3f0dd2-5d9f-42ad-804b-64c9c5bb61ab

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib
open Gratzer2026

theorem solution {α : Type*} [Lattice α] {S : Sublattice α} {x : S}
    (h : MeetReducible x) : MeetReducible (x : α) := by
  obtain ⟨u, v, hu, hv, huv⟩ := h
  refine ⟨u, v, hu, hv, ?_⟩
  rw [← huv]; rfl


