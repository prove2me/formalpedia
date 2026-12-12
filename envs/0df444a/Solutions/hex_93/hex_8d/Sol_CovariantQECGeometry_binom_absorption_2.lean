-- Prove2me | solution 2 for CovariantQECGeometry.binom_absorption
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:52:28.708544+00:00
-- url     : https://prove2.me/submissions/ddd79e9f-c6fa-4abc-a6a0-871ea7bfb62e

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem binom_eq : ∀ n k : Nat, binom n k = Nat.choose n k := by
  intro n
  induction n with
  | zero => intro k; cases k <;> simp [binom]
  | succ n ih => intro k; cases k with
    | zero => simp [binom]
    | succ k => simp [binom, ih, Nat.choose_succ_succ]

theorem solution :
    ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  intro n k
  rw [binom_eq, binom_eq]
  rw [Nat.add_one_mul_choose_eq n k]; ring
