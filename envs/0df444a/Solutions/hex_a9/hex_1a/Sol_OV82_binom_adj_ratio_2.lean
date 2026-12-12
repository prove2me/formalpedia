-- Prove2me | solution 2 for OV82.binom_adj_ratio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:42:34.811396+00:00
-- url     : https://prove2.me/submissions/c1f816f7-f912-4240-b180-77725fe468b0

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Lucas
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82


theorem binom_eq_choose (n k : Nat) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih => cases k with
    | zero => simp [binom]
    | succ k => rw [binom, ih, ih, Nat.choose_succ_succ]

theorem solution (n k : Nat) (h : k ≤ n) :
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  rw [binom_eq_choose, binom_eq_choose]
  have := Nat.choose_succ_right_eq n k
  linarith
