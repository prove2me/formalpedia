-- Prove2me | solution 1 for LangtonsAnt.boxSub_at
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:08.735372+00:00
-- url     : https://prove2.me/submissions/bdf740e5-6df2-4aef-acaa-1958d7914798

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox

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

private theorem bx_nsmul_add (a b : Nat) (w : Cell) :
    Cell.nsmul (a + b) w = Cell.nsmul a w + Cell.nsmul b w := by
  apply Cell.ext
  · show ((a + b : Nat) : Int) * w.x = (a : Int) * w.x + (b : Int) * w.x
    rw [Int.natCast_add, Int.add_mul]
  · show ((a + b : Nat) : Int) * w.y = (a : Int) * w.y + (b : Int) * w.y
    rw [Int.natCast_add, Int.add_mul]

private theorem bx_nsmul_nsmul (a b : Nat) (w : Cell) :
    Cell.nsmul a (Cell.nsmul b w) = Cell.nsmul (a * b) w := by
  apply Cell.ext
  · show (a : Int) * ((b : Int) * w.x) = ((a * b : Nat) : Int) * w.x
    rw [Int.natCast_mul, Int.mul_assoc]
  · show (a : Int) * ((b : Int) * w.y) = ((a * b : Nat) : Int) * w.y
    rw [Int.natCast_mul, Int.mul_assoc]

private theorem bx_add_zero (a : Cell) : a + ⟨0, 0⟩ = a := by
  apply Cell.ext <;> simp

/-! ### Boxes -/

/-! ### Substitutions -/

theorem lin_sub (ν : Nat → Nat) (j a b : Nat) : ∀ (vs : List Cell) (i : Nat),
    subC j a i vs + lin ν i (subVs j b i vs) = lin (upd ν j (a + b * ν j)) i vs
  | [], _ => bx_add_zero _
  | v :: vs, i => by
    have ih := lin_sub ν j a b vs (i + 1)
    by_cases e : i = j
    · have h1 : subC j a i (v :: vs) = Cell.nsmul a v + subC j a (i + 1) vs := by
        show (if i = j then _ else _) = _
        rw [if_pos e]
      have h2 : subVs j b i (v :: vs) = Cell.nsmul b v :: subVs j b (i + 1) vs := by
        show (if i = j then _ else _) :: _ = _
        rw [if_pos e]
      have h3 : upd ν j (a + b * ν j) i = a + b * ν j := by
        show (if i = j then _ else _) = _
        rw [if_pos e]
      rw [h1, h2]
      show Cell.nsmul a v + subC j a (i + 1) vs +
          (Cell.nsmul (ν i) (Cell.nsmul b v) + lin ν (i + 1) (subVs j b (i + 1) vs)) =
        Cell.nsmul (upd ν j (a + b * ν j) i) v + lin (upd ν j (a + b * ν j)) (i + 1) vs
      rw [h3, ← ih, bx_nsmul_nsmul, bx_nsmul_add, e, Nat.mul_comm (ν j) b]
      apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
    · have h1 : subC j a i (v :: vs) = subC j a (i + 1) vs := by
        show (if i = j then _ else _) = _
        rw [if_neg e]
      have h2 : subVs j b i (v :: vs) = v :: subVs j b (i + 1) vs := by
        show (if i = j then _ else _) :: _ = _
        rw [if_neg e]
      have h3 : upd ν j (a + b * ν j) i = ν i := by
        show (if i = j then _ else _) = _
        rw [if_neg e]
      rw [h1, h2]
      show subC j a (i + 1) vs + (Cell.nsmul (ν i) v + lin ν (i + 1) (subVs j b (i + 1) vs)) =
        Cell.nsmul (upd ν j (a + b * ν j) i) v + lin (upd ν j (a + b * ν j)) (i + 1) vs
      rw [h3, ← ih]
      apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega

theorem bcellSub_at (ν : Nat → Nat) (j a b : Nat) (c : BCell) :
    bcellAt ν (bcellSub j a b c) = bcellAt (upd ν j (a + b * ν j)) c := by
  show c.1 + subC j a 0 c.2 + lin ν 0 (subVs j b 0 c.2) = c.1 + lin (upd ν j (a + b * ν j)) 0 c.2
  rw [← lin_sub ν j a b c.2 0, Cell.add_assoc]

/-! ### A box without parameters -/

/-! ### The family of a line, as a box -/

/-! ### Lines -/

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
theorem solution (ν : Nat → Nat) (j a b : Nat) (B : Box) :
    boxAt (boxSub j a b B) ν = boxAt B (upd ν j (a + b * ν j)) := by
  unfold boxAt boxSub
  rw [List.map_map]
  exact List.map_congr_left (fun c _ => bcellSub_at ν j a b c)
