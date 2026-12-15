-- Prove2me | solution 1 for LangtonsAnt.cellOf_injective
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:23.03719+00:00
-- url     : https://prove2.me/submissions/b564c3dd-d8c5-4577-8db5-34913041c11f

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

theorem keyOf_cellOf (k : Nat) : keyOf (cellOf k) = k := by
  simp only [keyOf, cellOf]; omega

/-! ### The computable ant -/

/-! ### Black cells stay inside the window -/

/-! ### Runs -/

/-! ### Bit masks of explicit lists of keys -/

/-! ### The finite check behind hypothesis (H2) -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {k k' : Nat} (h : cellOf k = cellOf k') : k = k' := by
  rw [← keyOf_cellOf k, h, keyOf_cellOf]
