-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:59:58.651825+00:00
-- url     : https://prove2.me/submissions/b5e9e0ab-217e-4996-b6ff-de75cb9b43fb

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f : Nat → Rat) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN]
    have := ih (fun i hi => h i (by omega))
    have := h k (by omega)
    linarith
