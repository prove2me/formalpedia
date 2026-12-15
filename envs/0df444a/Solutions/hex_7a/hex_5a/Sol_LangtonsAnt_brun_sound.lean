-- Prove2me | solution 1 for LangtonsAnt.brun_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:49.712321+00:00
-- url     : https://prove2.me/submissions/02632381-1850-43ce-b475-aae8c22d70d4

import Definitions.hex_b5.hex_fe.Def_LangtonsAnt_Bitmask
import Theorems.hex_b4.hex_5b.Thm_LangtonsAnt_abs_bstep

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

/-- Flipping bit `k` changes bit `i` exactly when `i = k`. -/
theorem testBit_flip (g k i : Nat) :
    (g ^^^ (1 <<< k)).testBit i = (g.testBit i ^^ decide (k = i)) := by
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-! ### Black cells stay inside the window -/

theorem clean_bstep (b : BState) (h : Interior b.key) (hc : Clean b.grid) : Clean (bstep b).grid := by
  intro i hi
  have hi' : (b.grid.testBit i ^^ decide (b.key = i)) = true := by
    rw [← testBit_flip]; exact hi
  by_cases e : b.key = i
  · exact e ▸ h
  · apply hc
    simpa [e] using hi'

/-! ### Runs -/

/-! ### Bit masks of explicit lists of keys -/

/-! ### The finite check behind hypothesis (H2) -/

end LangtonsAnt

open LangtonsAnt in
theorem solution : ∀ (n : Nat) (b b' : BState), brun n b = some b' → Clean b.grid →
    run n b.abs = b'.abs ∧ Clean b'.grid := by
  intro n
  induction n with
  | zero =>
    intro b b' h hc
    simp only [brun, Option.some.injEq] at h
    subst h
    exact ⟨rfl, hc⟩
  | succ n ih =>
    intro b b' h hc
    simp only [brun] at h
    split at h
    · rename_i hi
      have := ih (bstep b) b' h (clean_bstep b hi hc)
      rw [abs_bstep b hi] at this
      exact this
    · cases h
