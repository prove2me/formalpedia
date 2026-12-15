-- Prove2me | solution 1 for LangtonsAnt.clearChkS_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:28.224419+00:00
-- url     : https://prove2.me/submissions/17c7f6b3-652a-4fd3-8dd1-f780250197ac

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
import Theorems.hex_51.hex_70.Thm_LangtonsAnt_Block_OkQ_all_ps

section
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ) {a : SDrift}
include hb

theorem solution {s : Int} (h : clearChkS a b.ps b.c'.pos s = true) : Clear a.lvl s q τ := by
  unfold clearChkS at h
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    intro i hi
    by_cases e : i = q
    · rw [e, ← hb.pos']
      exact of_decide_eq_true h2
    · exact of_decide_eq_true (hb.all_ps h1 i (by omega))
  · right
    intro i hi
    by_cases e : i = q
    · rw [e, ← hb.pos']
      exact of_decide_eq_true h2
    · exact of_decide_eq_true (hb.all_ps h1 i (by omega))

end
