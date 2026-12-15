-- Prove2me | solution 1 for LangtonsAnt.safeChk_soundQ
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:29.309527+00:00
-- url     : https://prove2.me/submissions/6f2a2097-50d0-4378-bd15-d46f08ee8936

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
import Theorems.hex_51.hex_70.Thm_LangtonsAnt_Block_OkQ_all_ps

section
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)
include hb

theorem solution {d : SDrift} {s : Int} (h : safeChk d b.ps b.c'.pos s = true) : Safe d.lvl s q τ := by
  unfold safeChk at h
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨fun i hi => of_decide_eq_true (hb.all_ps h1 i hi), ?_⟩
    rw [← hb.pos']
    exact of_decide_eq_true h2
  · right
    intro i hi
    by_cases e : i = q
    · rw [e, ← hb.pos']
      exact of_decide_eq_true h2
    · exact of_decide_eq_true (hb.all_ps h1 i (by omega))

end
