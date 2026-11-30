-- Prove2me | solution 1 for N4Code.card_two_eq_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:49:36.3088+00:00
-- url     : https://prove2.me/submissions/9cab060d-a3e7-4d33-8b79-f0170843c633

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (hcard : s.card = 2) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : s = {a, b} := by
  have hsub : s ⊆ ({a, b} : Finset α) := by
    intro x hx
    by_contra hxab
    have hx1 : x ≠ a := by
      intro h
      exact hxab (by simp [h])
    have hx2 : x ≠ b := by
      intro h
      exact hxab (by simp [h])
    have hins : insert x ({a, b} : Finset α) ⊆ s := by
      intro y hy
      simp at hy
      rcases hy with rfl | rfl | rfl <;> simp [ha, hb, hx]
    have hcard3 : (insert x ({a, b} : Finset α)).card = 3 := by
      simp [hx1, hx2, hab]
    have hle : 3 ≤ s.card := by
      rw [← hcard3]
      exact Finset.card_le_card hins
    omega
  have hcard2 : ({a, b} : Finset α).card = 2 := by simp [hab]
  exact Finset.eq_of_subset_of_card_le hsub (by omega)
end N4Code
