-- Prove2me | solution 1 for Gratzer2026.upper_cover_unique
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:07.235307+00:00
-- url     : https://prove2.me/submissions/d48c2dad-3231-4837-9143-a84190321d8a

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib
open Gratzer2026

theorem solution {α : Type*} [Lattice α] {c b b' : α} (hT : ¬ MeetReducible c)
    (hb : c ⋖ b) (hb' : c ⋖ b') : b = b' := by
  by_contra hne
  apply hT
  refine ⟨b, b', hb.lt, hb'.lt, ?_⟩
  have h1 : c ≤ b ⊓ b' := le_inf hb.le hb'.le
  rcases h1.lt_or_eq with h | h
  · exfalso
    have hlt : b ⊓ b' < b := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro heq
      have hbb : b ≤ b' := by rw [← heq]; exact inf_le_right
      rcases hbb.lt_or_eq with h2 | h2
      · exact hb'.2 hb.lt h2
      · exact hne h2
    exact hb.2 h hlt
  · exact h.symm


