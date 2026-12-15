-- Prove2me | solution 1 for LangtonsAnt.shiftedBelow_col
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:24.043529+00:00
-- url     : https://prove2.me/submissions/b8ca421a-55c9-4fb4-b7ec-a8119b0b0c5d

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

/-! ### The computable ant -/

/-! ### Black cells stay inside the window -/

/-! ### Runs -/

/-! ### Bit masks of explicit lists of keys -/

/-! ### The finite check behind hypothesis (H2) -/

theorem shiftedBelow_testBit {g0 g1 : Nat} (h : ShiftedBelow g0 g1) (j : Nat) (hj : j < 4606) :
    g1.testBit j = g0.testBit (514 + j) := by
  have e := congrArg (fun g => Nat.testBit g j) h
  simp only [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow] at e
  have h1 : 514 + j < 5120 := by omega
  simp [hj, h1] at e
  exact e.symm

end LangtonsAnt

open LangtonsAnt in
theorem solution {g0 g1 : Nat} (h : ShiftedBelow g0 g1) (h0 : Clean g0) (h1 : Clean g1)
    (z : Cell) (hz : z.x + z.y ≤ -25) :
    (decide (InWin (z + ⟨-2, -2⟩)) && g1.testBit (keyOf (z + ⟨-2, -2⟩))) =
      (decide (InWin z) && g0.testBit (keyOf z)) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw, hb⟩
    have hi := h1 _ hb
    simp only [InWin, Cell.add_x, Cell.add_y] at hw
    simp only [Interior, keyOf, Cell.add_x, Cell.add_y] at hi
    have hw' : InWin z := by simp only [InWin]; omega
    have hk : keyOf z = 514 + keyOf (z + ⟨-2, -2⟩) := by
      simp only [keyOf, Cell.add_x, Cell.add_y]; omega
    have hlt : keyOf (z + ⟨-2, -2⟩) < 4606 := by
      simp only [keyOf, Cell.add_x, Cell.add_y]; omega
    refine ⟨hw', ?_⟩
    rw [hk, ← shiftedBelow_testBit h _ hlt]
    exact hb
  · rintro ⟨hw, hb⟩
    have hi := h0 _ hb
    simp only [InWin] at hw
    simp only [Interior, keyOf] at hi
    have hw' : InWin (z + ⟨-2, -2⟩) := by
      simp only [InWin, Cell.add_x, Cell.add_y]; omega
    have hk : keyOf z = 514 + keyOf (z + ⟨-2, -2⟩) := by
      simp only [keyOf, Cell.add_x, Cell.add_y]; omega
    have hlt : keyOf (z + ⟨-2, -2⟩) < 4606 := by
      simp only [keyOf, Cell.add_x, Cell.add_y]; omega
    refine ⟨hw', ?_⟩
    rw [shiftedBelow_testBit h _ hlt, ← hk]
    exact hb
