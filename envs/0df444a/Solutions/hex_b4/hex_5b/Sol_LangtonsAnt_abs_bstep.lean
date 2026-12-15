-- Prove2me | solution 1 for LangtonsAnt.abs_bstep
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:23.536837+00:00
-- url     : https://prove2.me/submissions/30c1ca00-f3f7-4969-8276-4c6c49208db2

import Definitions.hex_b5.hex_fe.Def_LangtonsAnt_Bitmask

/-
A computable model of the ant, and the proof that it simulates the real one.

The grid is stored as one natural number (bit `k` set = the cell with key `k` is
black). Cell `(x, y)` has key `(x + y + 64) * 128 + (x + 64)`; the cells with
`-64 ≤ x < 64` and `x + y ≥ -64` (the window) are in bijection with the natural
numbers. With this numbering, and away from the boundary of the window,

* a step north / east / south / west changes the key by `+128 / +129 / -128 / -129`;
* the translation by `(-2, -2)` changes the key by `-514`;
* a cell lies in the half-plane `x + y ≤ -25` exactly when its key is below `5120`.

Lean's kernel computes with natural numbers natively, so statements about this
model can be checked by plain evaluation (`decide +kernel`).
-/

namespace LangtonsAnt

/-! ### Keys and cells -/

theorem inWin_cellOf (k : Nat) : InWin (cellOf k) := by
  simp only [InWin, cellOf]; omega

theorem keyOf_cellOf (k : Nat) : keyOf (cellOf k) = k := by
  simp only [keyOf, cellOf]; omega

theorem cellOf_keyOf (z : Cell) (h : InWin z) : cellOf (keyOf z) = z := by
  simp only [InWin] at h
  apply Cell.ext <;> simp only [keyOf, cellOf] <;> omega

/-! ### The computable ant -/

theorem cellOf_move (k : Nat) (d : Dir) (h : Interior k) : cellOf (move k d) = cellOf k + d.vec := by
  simp only [Interior] at h
  cases d
  · show cellOf (k + 128) = cellOf k + ⟨0, 1⟩
    apply Cell.ext <;> simp only [cellOf, Cell.add_x, Cell.add_y] <;> omega
  · show cellOf (k + 129) = cellOf k + ⟨1, 0⟩
    apply Cell.ext <;> simp only [cellOf, Cell.add_x, Cell.add_y] <;> omega
  · show cellOf (k - 128) = cellOf k + ⟨0, -1⟩
    apply Cell.ext <;> simp only [cellOf, Cell.add_x, Cell.add_y] <;> omega
  · show cellOf (k - 129) = cellOf k + ⟨-1, 0⟩
    apply Cell.ext <;> simp only [cellOf, Cell.add_x, Cell.add_y] <;> omega

/-- Flipping bit `k` changes bit `i` exactly when `i = k`. -/
theorem testBit_flip (g k i : Nat) :
    (g ^^^ (1 <<< k)).testBit i = (g.testBit i ^^ decide (k = i)) := by
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem abs_col_pos (b : BState) : b.abs.col b.abs.pos = b.grid.testBit b.key := by
  simp [BState.abs, inWin_cellOf, keyOf_cellOf]

/-! ### Black cells stay inside the window -/

/-! ### Runs -/

/-! ### Bit masks of explicit lists of keys -/

/-! ### The finite check behind hypothesis (H2) -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (b : BState) (h : Interior b.key) : (bstep b).abs = step b.abs := by
  have hturn : turn b.abs = if b.grid.testBit b.key then b.dir.left else b.dir.right := by
    simp only [turn, abs_col_pos]; rfl
  apply State.ext
  · funext z
    show (decide (InWin z) && (b.grid ^^^ (1 <<< b.key)).testBit (keyOf z)) =
      if z = cellOf b.key then !(decide (InWin z) && b.grid.testBit (keyOf z))
      else (decide (InWin z) && b.grid.testBit (keyOf z))
    rw [testBit_flip]
    by_cases hz : z = cellOf b.key
    · subst hz
      simp [inWin_cellOf, keyOf_cellOf]
    · by_cases hw : InWin z
      · have hk : b.key ≠ keyOf z := by
          intro e
          exact hz (by rw [e, cellOf_keyOf z hw])
        simp [hz, hw, hk]
      · simp [hz, hw]
  · show cellOf (move b.key _) = cellOf b.key + (turn b.abs).vec
    rw [hturn]
    exact cellOf_move _ _ h
  · show (if b.grid.testBit b.key then b.dir.left else b.dir.right) = turn b.abs
    rw [hturn]
