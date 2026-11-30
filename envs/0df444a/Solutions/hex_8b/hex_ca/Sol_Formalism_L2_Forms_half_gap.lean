-- Prove2me | solution 1 for Formalism.L2.Forms.half_gap
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T23:26:14.1374+00:00
-- url     : https://prove2.me/submissions/b555bfab-7a75-4137-b87f-3522acd5e4b4

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution (a b : ℚ) (ha : ∃ z : ℤ, a = z + 1 / 2) (hb : ∃ z : ℤ, b = z) (hab : b < a) : b + 1 / 2 ≤ a := by
  rcases ha with ⟨za, rfl⟩
  rcases hb with ⟨zb, rfl⟩
  have hq : (zb : ℚ) < ((za + 1 : ℤ) : ℚ) := by
    rw [Int.cast_add, Int.cast_one]
    linarith
  have hz : zb < za + 1 := (Int.cast_lt (R := ℚ)).1 hq
  have hle : zb ≤ za := Int.le_of_lt_add_one hz
  have hleQ : (zb : ℚ) ≤ (za : ℚ) := (Int.cast_le (R := ℚ)).2 hle
  linarith
