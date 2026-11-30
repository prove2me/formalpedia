-- Prove2me | solution 1 for TreeStack.universal_stackable_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:14:19.335795+00:00
-- url     : https://prove2.me/submissions/42801a02-206f-4ec7-8a8b-8ed7994a1bf1

import Mathlib
import Definitions.hex_5c.hex_a5.Def_TreeStack_Basic
import Definitions.hex_dc.hex_4c.Def_TreeStack_PebblingMove
import Theorems.hex_2c.hex_8f.Thm_TreeStack_mass_move_add_one
import Theorems.hex_84.hex_c9.Thm_TreeStack_stackable_of_step
import Theorems.hex_ec.hex_eb.Thm_TreeStack_oneOn_apply
import Theorems.hex_6b.hex_dd.Thm_TreeStack_mass_oneOn
import Theorems.hex_4b.hex_e0.Thm_TreeStack_universal_stackable_gt_card
import Theorems.hex_5b.hex_fb.Thm_TreeStack_exists_two_le_of_card_lt_mass
import Theorems.hex_7d.hex_6e.Thm_TreeStack_mem_support_iff
attribute [local simp] TreeStack.mem_support_iff


attribute [local simp] TreeStack.oneOn_apply
attribute [local simp] TreeStack.mass_oneOn

set_option autoImplicit false
open TreeStack
namespace TreeStack
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} {t : ℕ}
    (hconn : G.Connected) (hU : UniversalStackable G t) (ht : 2 ≤ t) :
    UniversalStackable G (t + 1) := by
  intro C hCmass
  by_cases hstack : Stackable G C
  · exact hstack
  have hcard : Fintype.card V < t := universal_stackable_gt_card hU ht
  have hmassgt : Fintype.card V < mass C := by omega
  obtain ⟨u, hu⟩ := exists_two_le_of_card_lt_mass C hmassgt
  obtain ⟨v, huv⟩ := hconn.preconnected.exists_adj_of_nontrivial u
  let D := move C u v
  have hstep : PebbleStep G C D := ⟨u, v, huv, hu, rfl⟩
  have hdrop := mass_move_add_one C huv.ne hu
  have hDmass : mass D = t := by
    dsimp [D] at hdrop ⊢
    omega
  exact stackable_of_step hstep (hU D hDmass)
end TreeStack
