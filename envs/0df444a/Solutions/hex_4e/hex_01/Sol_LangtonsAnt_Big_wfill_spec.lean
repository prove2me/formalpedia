-- Prove2me | solution 1 for LangtonsAnt.Big.wfill_spec
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:57.884648+00:00
-- url     : https://prove2.me/submissions/2fa14ec7-1dcf-4675-839a-693a5a9247bf

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
import Theorems.hex_21.hex_f6.Thm_LangtonsAnt_Big_wcol_set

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

/-! ### The window -/

/-! ### Running in the window -/

/-! ### A level above which no cell is black -/

/-! ### The certificate, in the window -/

/-! ### The search -/

/-! ### The window of a walk -/

/-! ### The window of a state of the checker -/

theorem wfill_empty (o : Cell) : ∀ (l : List Cell) (g : ByteArray), g.size = 0 → (l.foldl (wfill1 o) g).size = 0
  | [], _, h => h
  | a :: l, g, h => by
    rw [List.foldl_cons]
    apply wfill_empty o l
    unfold wfill1
    cases hi : widx o a with
    | none => exact ByteArray.size_empty
    | some i =>
      dsimp only
      rw [dif_neg (by omega : ¬ i < g.size)]
      exact ByteArray.size_empty

end Big

end LangtonsAnt

open LangtonsAnt in
theorem solution (o : Cell) : ∀ (l : List Cell) (g : ByteArray), (l.foldl (Big.wfill1 o) g).size ≠ 0 →
    ∀ z, Big.wcol o (l.foldl (Big.wfill1 o) g) z = (Big.wcol o g z || decide (z ∈ l))
| [], g, _, z => by simp
  | a :: l, g, hs, z => by
    rw [List.foldl_cons] at hs ⊢
    have hne : (Big.wfill1 o g a).size ≠ 0 := fun h0 => hs (Big.wfill_empty o l _ h0)
    cases hi : Big.widx o a with
    | none =>
      have e : Big.wfill1 o g a = ByteArray.empty := by
        unfold Big.wfill1
        rw [hi]
      rw [e] at hne
      exact absurd ByteArray.size_empty hne
    | some i =>
      by_cases hlt : i < g.size
      · have e : Big.wfill1 o g a = g.set i 1 hlt := by
          unfold Big.wfill1
          rw [hi]
          dsimp only
          rw [dif_pos hlt]
        rw [e] at hs ⊢
        rw [solution o l _ hs z, Big.wcol_set o g a i hi hlt]
        by_cases ez : z = a
        · rw [if_pos ez, ez]
          simp
        · rw [if_neg ez]
          simp [ez]
      · have e : Big.wfill1 o g a = ByteArray.empty := by
          unfold Big.wfill1
          rw [hi]
          dsimp only
          rw [dif_neg hlt]
        rw [e] at hne
        exact absurd ByteArray.size_empty hne
