-- Prove2me | solution 1 for LangtonsAnt.wfill_spec
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:56.296936+00:00
-- url     : https://prove2.me/submissions/3e920f74-8b5c-46b3-a3f6-4a0142032306

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_d5.hex_13.Thm_LangtonsAnt_wcol_set

/-
A window of the grid as an array of bytes: a faster search for the highway of a single state.

The checker computes with a hash set of black cells (`CSt`), and a step of the ant costs a look-up
and an insertion or a deletion in that set. For the states with three near cells, of which there
are several thousand million, this file has a second representation: the cells `(x, y)` with
`o.x ≤ x < o.x + 512` and `o.y ≤ y < o.y + 512` are the bytes of an array, and all other cells
are white. A step reads and writes one byte.

* `wrun2` runs the ant in the window, and gives up when it would leave the window; `wrun2_sound`:
  what it returns is the state of the run.
* `wcert` tests the hypotheses of the Highway Lemma for a block on the smallest half-strip that
  contains the cells of the block, as `certChk` does. It cannot go through a list of the black
  cells; it goes through the cells of the half-strip up to a level above which no cell is black.
  Such a level is known for each of the four drifts (`Bound`, `Bnd`): a block raises it by at
  most 104.
* `wfind` is the search of `findSparse` in the window; `wfind_sound`: if it returns `true`, the
  state has a certificate of the Highway Lemma after some number of blocks.
* `fastNear` is the walk of `walkNear` for the last level: it keeps the window of the walk next
  to its hash set, and for a cell on which the ant stands for the first time it first tries
  `wfind` in a copy of the window with that cell made black, and `singleFrom` if that gives up.
  `fastNear_sound`: it closes what `walkNear singleFrom` closes.
* `single3` is the search for a state from its start: in a window first.

Nothing here is trusted beyond the kernel: the functions are proved correct for whatever they
return, and where the window is too small they return `false` and the caller takes the old way.
-/

namespace LangtonsAnt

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

end LangtonsAnt

open LangtonsAnt in
theorem solution (o : Cell) : ∀ (l : List Cell) (g : ByteArray), (l.foldl (wfill1 o) g).size ≠ 0 →
    ∀ z, wcol o (l.foldl (wfill1 o) g) z = (wcol o g z || decide (z ∈ l))
| [], g, _, z => by simp
  | a :: l, g, hs, z => by
    rw [List.foldl_cons] at hs ⊢
    have hne : (wfill1 o g a).size ≠ 0 := fun h0 => hs (wfill_empty o l _ h0)
    cases hi : widx o a with
    | none =>
      have e : wfill1 o g a = ByteArray.empty := by
        unfold wfill1
        rw [hi]
      rw [e] at hne
      exact absurd ByteArray.size_empty hne
    | some i =>
      by_cases hlt : i < g.size
      · have e : wfill1 o g a = g.set i 1 hlt := by
          unfold wfill1
          rw [hi]
          dsimp only
          rw [dif_pos hlt]
        rw [e] at hs ⊢
        rw [solution o l _ hs z, wcol_set o g a i hi hlt]
        by_cases ez : z = a
        · rw [if_pos ez, ez]
          simp
        · rw [if_neg ez]
          simp [ez]
      · have e : wfill1 o g a = ByteArray.empty := by
          unfold wfill1
          rw [hi]
          dsimp only
          rw [dif_neg hlt]
        rw [e] at hne
        exact absurd ByteArray.size_empty hne
