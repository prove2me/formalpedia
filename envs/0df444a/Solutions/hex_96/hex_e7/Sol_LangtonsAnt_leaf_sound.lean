-- Prove2me | solution 1 for LangtonsAnt.leaf_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:34.867449+00:00
-- url     : https://prove2.me/submissions/435fc355-81d3-4bb2-b58d-6dfa524b613c

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
import Theorems.hex_8f.hex_41.Thm_LangtonsAnt_checkL_sound
import Theorems.hex_4d.hex_68.Thm_LangtonsAnt_lineBox_at
import Theorems.hex_60.hex_ac.Thm_LangtonsAnt_listFrom_sound
import Theorems.hex_30.hex_3e.Thm_LangtonsAnt_ofCells_congr
import Theorems.hex_0e.hex_f9.Thm_LangtonsAnt_sameB_at

/-
Boxes, and a checker for coverings of a box
(`proofs/langtons_ant/three_black_cells_covering.md`, Sections 3.2 and 5).

The families of `CoverFamilies.lean` have two black cells and two parameters, and their coverings
have the form of `proofs/langtons_ant/two_black_cells.md`, Section 6.3. Here a family has any number
of cells and of parameters, and a covering may use every guard that the stack checker accepts:
opposite stretches, stretches by several periods, crossings in blocks of any length.

* A *box* is a list of cells, each with a vector for every parameter: `boxAt B ν` is the list of
  the cells `z + Σ ν j · v j`. Every parameter runs through all natural numbers. A lower bound, a
  fixed value and a progression are substitutions `a + b n` for a parameter `n` (`boxSub`), and
  they give a box again (`boxSub_at`).
* A *certificate* is a list of integers, which comes from outside and is not trusted. It is a
  tree, written in prefix form:

      0 f                       the box does not depend on its parameters, and `findSparse` finds
                                the highway of its state within `f` blocks;
      1 line uses               a line of the stack checker, as numbers (below), that the checker
                                accepts, and for every stretch of the line three numbers `j m q`:
                                the box is the family of the line in which that stretch is applied
                                `m + q n` times, where `n` is the parameter `j` of the box;
      2 j δ c₀ … c_{δ-1} c      certificates for the boxes with the parameter `j` equal to
                                `0, …, δ - 1`, and one for the box with the parameter `j` at least `δ`;
      3 j p c₀ … c_{p-1}        certificates for the boxes in which the parameter `j` is `r + p n`,
                                for every `r < p`.

  A line is `kind ns stretches ncells cells final drift nrules rules`, with the numbers of a line
  `CERT` (`kind` 0), `CERTQ` (1) or `CERTP` (2) of the program `stackcheck` in their order.
* `coverBox_sound`: if `coverBox` accepts a certificate for a box, every member of the box reaches
  the highway. `coverTree_sound` is the same with the lines apart: `coverTree` tests the tree and
  returns the lines of its leaves, and the theorem has the answers of the checker for these lines
  as a hypothesis.

What the functions read is not trusted and need not be: the theorem holds whatever the list is.
The test of a leaf compares the box with the family of the line as Lean computes it from the
stretches and the cells of the line (`lineBox`, `lineBox_at`), so that nothing rests on how the
caller understands a line.
-/

namespace LangtonsAnt

/-! ### Sums of cells -/

/-! ### Boxes -/

/-! ### Substitutions -/

/-! ### A box without parameters -/

/-! ### The family of a line, as a box -/

/-! ### Lines -/

theorem Line.sound {l : Line} (h : l.ok = true) (ν : Nat → Nat) :
    ReachesHighway l.w (memberL ν (specs0 0 l.ds) l.cells) := by
  unfold Line.ok at h
  by_cases ht : l.timed = true
  · rw [if_pos ht] at h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ids, L, ids'⟩ := x
    exact (listFrom_sound hx ν).1
  · rw [if_neg ht] at h
    exact checkL_sound h ν

/-! ### Reading a line

Nothing is proved about these functions, and nothing has to be. They are as strict as the program
`stackcheck` is. -/

/-! ### The pieces of a certificate

A function that reads a certificate returns the rest of the list and the lines of the leaves that
it has read. It does not ask the checker about these lines: the theorems below have the answers
of the checker as a hypothesis, and `coverBox` asks for them at the end. So a caller that has many
boxes with the same lines can ask the checker once for every line. -/

/-! ### Coverings -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {k : Nat} {B : Box} {l : Line} {us : List Use} (h : leafFits k B l us = true)
    (hl : l.ok = true) (ν : Nat → Nat) : Good (boxAt B ν) := by
  unfold leafFits at h
  rw [Bool.and_eq_true] at h
  have hm : ofCells (boxAt B ν) = memberL (useNu us ν) (specs0 0 l.ds) l.cells := by
    rw [ofCells_congr (sameB_at h.2 ν), lineBox_at k us ν h.1]
    rfl
  show ∃ w, ReachesHighway w (ofCells (boxAt B ν))
  rw [hm]
  exact ⟨l.w, l.sound hl _⟩
