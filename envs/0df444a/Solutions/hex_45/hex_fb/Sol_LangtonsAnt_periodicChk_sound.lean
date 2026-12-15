-- Prove2me | solution 1 for LangtonsAnt.periodicChk_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:32:02.834894+00:00
-- url     : https://prove2.me/submissions/d5e13740-cec0-41c8-ae39-876a324529d8

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_71.hex_f8.Thm_LangtonsAnt_shiftChk_sound

/-
A checker for guards (`proofs/langtons_ant/two_black_cells.md`, Section 4).

The guard program `proofs/langtons_ant/scripts/langton_guard.c` finds, for a base state and one or two stretches, a
guard in the sense of `Stretch.lean`, and can print it: the rules, with their seams, and the
block of the final certificate. This file defines a function that reads such a list and tests
every hypothesis of every rule, and proves: if the function returns `true`, every member of the
family reaches the highway. So the C program does not have to be trusted; what it prints is
checked.

The checker computes with a finite set of black cells (`Std.HashSet`). All statements "for all
cells of a level" are reduced to statements about the black cells of two states: if the black
cells of a level have black translates, and the black cells of the translated level come from
black cells, the two levels agree everywhere.
-/
import Std.Data.HashSet

namespace LangtonsAnt

/-! ### The computable ant -/

/-! ### Drifts -/

-- the proofs below never need the value of `P`; this keeps the elaborator from unfolding 104 steps

/-! ### Comparing two colorings on all cells -/

/-! ### A block, as the checker sees it -/

theorem Block.Ok.col {b : Block} {τ : State} (hb : b.Ok τ) (z : Cell) : b.c.black.contains z = τ.col z := by
  rw [← hb.start]; rfl

/-! ### The tests of the rules -/

/-! ### The certificate -/

/-! ### One stretch -/

/-! ### Families -/

/-! ### No stretch: a single state -/

/-! ### Two stretches -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {lo hi : Int}
    (h : periodicChk d b lo hi = true) :
    ∀ z, lo ≤ d.lvl.lev z → d.lvl.lev z < hi → τ.col z = τ.col (z - d.lvl.u) := by
  intro z h1 h2
  have key := shiftChk_sound (f := fun z => b.c.black.contains z) (g := fun z => b.c.black.contains z)
    (fun z hz => hb.blk z (by rw [← hb.col z]; exact hz))
    (fun z hz => hb.blk z (by rw [← hb.col z]; exact hz)) h (z - d.vec)
    (by
      have e : d.lev (z - d.vec) + 4 = d.lev z := by
        have := d.lev_add_vec (z - d.vec)
        rw [Cell.sub_add_cancel] at this
        omega
      rw [e]
      exact decide_eq_true ⟨h1, h2⟩)
  rw [Cell.sub_add_cancel] at key
  show τ.col z = τ.col (z - d.vec)
  rw [← hb.col z, ← hb.col (z - d.vec)]
  exact key
