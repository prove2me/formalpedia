-- Prove2me | solution 1 for LangtonsAnt.Reached.after
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:22.060656+00:00
-- url     : https://prove2.me/submissions/1731ba70-0b46-427f-a684-5f8b990b5ecf

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
import Theorems.hex_c6.hex_b3.Thm_LangtonsAnt_HighwayCert_pos_eq
import Theorems.hex_dd.hex_f3.Thm_LangtonsAnt_HighwayCert_shift
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_f3.hex_34.Thm_LangtonsAnt_run_shift
import Theorems.hex_c7.hex_a2.Thm_LangtonsAnt_stack_agree

section
open LangtonsAnt
variable {σ : State} {As₀ : List Layer} {V : Cell → Prop} {k : Nat} {τ : State} {K : Nat}

theorem solution {As : List Layer} (h : Reached σ As₀ V k τ As K) {Q : Nat} {w : Cell}
    {R : Cell → Prop} (hQ : 0 < Q) (c : HighwayCert Q w R τ) (hside : Sided R As) :
    ∃ a, (∀ z, R z → mvs As z = z + a) ∧
      ∀ j, (run (k + K + j) (stack As₀ σ)).pos = (run j τ).pos + a := by
  obtain ⟨a, hmv, hag⟩ := stack_agree (τ := τ) (c.path 0 hQ) h.stacked hside
  refine ⟨a, hmv, fun j => ?_⟩
  rw [run_add, h.stretched, (c.shift a).pos_eq hQ hag j, run_shift]
  rfl

end
