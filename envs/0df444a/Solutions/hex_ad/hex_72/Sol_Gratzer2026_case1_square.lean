-- Prove2me | solution 1 for Gratzer2026.case1_square
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:16.295166+00:00
-- url     : https://prove2.me/submissions/cf508fe0-838a-45f9-bdc2-03443e663a9e

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib
open Gratzer2026

theorem solution {α : Type*} [Lattice α] {a b c x : α} (hlow : ∀ z, z < c → z ≤ a)
    (hup : ∀ z, c < z → b ≤ z) (hac : a < c) (hcb : c < b) (hax : a < x) (hxb : x < b)
    (hxc : x ≠ c) : c ⊓ x = a ∧ c ⊔ x = b := by
  constructor
  · apply le_antisymm
    · apply hlow
      refine lt_of_le_of_ne inf_le_left ?_
      intro h
      have hcx : c ≤ x := by rw [← h]; exact inf_le_right
      exact lt_irrefl x (lt_of_lt_of_le hxb (hup x (lt_of_le_of_ne hcx (Ne.symm hxc))))
    · exact le_inf hac.le hax.le
  · apply le_antisymm
    · exact sup_le hcb.le hxb.le
    · apply hup
      refine lt_of_le_of_ne le_sup_left ?_
      intro h
      have hcx : x ≤ c := by rw [h]; exact le_sup_right
      exact lt_irrefl a (lt_of_lt_of_le hax (hlow x (lt_of_le_of_ne hcx hxc)))


