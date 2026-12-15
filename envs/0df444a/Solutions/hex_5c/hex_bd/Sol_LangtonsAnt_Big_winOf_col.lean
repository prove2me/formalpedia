-- Prove2me | solution 1 for LangtonsAnt.Big.winOf_col
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:28.643941+00:00
-- url     : https://prove2.me/submissions/47146d5c-e0b7-4419-8074-17b189e39212

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
import Theorems.hex_4e.hex_01.Thm_LangtonsAnt_Big_wfill_spec

/-
The window of `Fast.lean`, with 1024 by 1024 cells.

Behind the far first cells the trees have single states whose cells lie as far as 770 cells from
the origin, and such a state does not fit into the window of 512 by 512 cells. The search then
takes the way of the hash set. In one box of states with two cells that was looked at (the box
number 272 of the residue 25), 2.7 million single states of the trees have late highways, after
220,000 steps on the average, and a fifth of a sample of them does not fit into the window; each
of these takes 0.05 seconds with the hash set, and the check of the box more than ten hours.

This file is the part of `Fast.lean` that depends on the size of the window, written once more
with 1024 in the place of 512, in the namespace `Big`: the definitions and the proofs are the
same, word for word. What does not depend on the size (the levels above which no cell is black,
the scan of a half-strip, the drift of a block) is taken from `Fast.lean`. A copy of a window of
this size takes four times as long, so that it is tried after the small one (`single3B`).
-/

namespace LangtonsAnt

namespace Big

/-! ### Arrays of bytes -/

theorem blankWin_get (i : Nat) (h : i < blankWin.size) : blankWin[i] = 0 := by
  rw [ByteArray.getElem_eq_getElem_data]
  exact Array.getElem_replicate (n := 1024 * 1024) (v := (0 : UInt8)) (i := i) _

/-! ### The window -/

/-! ### Running in the window -/

/-! ### A level above which no cell is black -/

/-! ### The certificate, in the window -/

/-! ### The search -/

/-! ### The window of a walk -/

/-! ### The window of a state of the checker -/

theorem wcol_blank (o z : Cell) : wcol o blankWin z = false := by
  unfold wcol
  cases widx o z with
  | none => rfl
  | some i =>
    dsimp only
    by_cases h : i < blankWin.size
    · rw [dif_pos h, blankWin_get]
      rfl
    · rw [dif_neg h]

end Big

end LangtonsAnt

open LangtonsAnt in
theorem solution {o : Cell} {c : CSt} (hs : (Big.winOf o c).size ≠ 0) (z : Cell) :
    Big.wcol o (Big.winOf o c) z = c.black.contains z := by
  unfold Big.winOf at hs ⊢
  rw [Std.HashSet.fold_eq_foldl_toList] at hs ⊢
  rw [Big.wfill_spec o _ _ hs z, Big.wcol_blank, Bool.false_or]
  cases hc : c.black.contains z with
  | true => exact decide_eq_true (mem_toList_of_contains c.black z hc)
  | false =>
    apply decide_eq_false
    intro hm
    have := Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp hm)
    rw [hc] at this
    cases this
