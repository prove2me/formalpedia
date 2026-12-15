-- Prove2me | solution 1 for LangtonsAnt.lineSound_accSet
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:58.983022+00:00
-- url     : https://prove2.me/submissions/c8192d56-8613-456f-bf84-6ba7f692807a

import Definitions.hex_0a.hex_56.Def_LangtonsAnt_LineSet
import Theorems.hex_99.hex_3f.Thm_LangtonsAnt_Line_soundQ

/-
The lines of the leaves of a box, checked once.

`B1` and `B1q` give the line of every leaf of every tree to the check of lines. Behind the far
first cells the same line is the leaf of many trees: one box of states with two cells can have
1.2 million leaves with a line, and 0.4 million different lines.

Here the lines come in a list `L`, beside the trees. `accSet L` is the set of the families of the
lines of the list that `Line.okQ` accepts: of a line, its stretches, its cells and the drift of its
final highway, which are all that the statement about a line names. `B1s S oracle` is `B1` with,
for the line of a leaf, the question whether the family of the line is in the set `S`.

* `lineSound_accSet`: the check `fun l => (accSet L).contains l.key` is sound for lines.
* `three_black_cells_s`: the theorem `three_black_cells`, with, for every box of states with two
  cells behind the far first cells, `true` from `B1`, from `B1q`, or from `B1s (accSet L)` for some
  list `L`.

The list `L` is not trusted, any more than the trees are: a line that the check does not accept is
not in the set, and a leaf whose family is not in the set is refused. The lines of the leaves of
the trees need no rules then; only their stretches and their cells are read.
-/

namespace LangtonsAnt

theorem accInto_sound : ∀ (L : List Line) (S : Std.HashSet FamKey),
    (∀ k, S.contains k = true → k.Covered) → ∀ k, (accInto S L).contains k = true → k.Covered
  | [], _, hS, k, h => hS k h
  | l :: L, S, hS, k, h => by
    have h' : (accInto (if l.okQ then S.insert l.key else S) L).contains k = true := h
    refine accInto_sound L _ (fun k' hk' => ?_) k h'
    by_cases hl : l.okQ = true
    · rw [if_pos hl, Std.HashSet.contains_insert, Bool.or_eq_true] at hk'
      rcases hk' with e | hk'
      · rw [← eq_of_beq e]
        exact fun ν => Line.soundQ hl ν
      · exact hS k' hk'
    · rw [if_neg hl] at hk'
      exact hS k' hk'

theorem accSet_sound (L : List Line) (k : FamKey) (h : (accSet L).contains k = true) : k.Covered :=
  accInto_sound L ∅ (fun k' hk' => by simp at hk') k h

end LangtonsAnt

open LangtonsAnt in
theorem solution (L : List Line) : LineSound (fun l => (accSet L).contains l.key) :=
  fun l h ν => accSet_sound L l.key h ν
