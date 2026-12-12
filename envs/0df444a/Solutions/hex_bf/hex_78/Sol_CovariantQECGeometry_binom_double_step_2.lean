-- Prove2me | solution 2 for CovariantQECGeometry.binom_double_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:52:46.396423+00:00
-- url     : https://prove2.me/submissions/3ce1a164-cc73-462b-9aba-52daa5dd5919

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
    ∀ k : Nat, 1 ≤ k → 2 * binom (2 * k) k ≤ binom (2 * (k + 1)) (k + 1) := by
  intro k hk
  rw [binom_eq, binom_eq]
  have h : 2 * (k+1) = (2*k+1)+1 := by ring
  rw [h, Nat.choose_succ_succ, Nat.choose_symm_half k]
  have := Nat.choose_le_succ (2*k) k
  have h2 : (2*k).succ = 2*k+1 := rfl
  rw [h2] at this
  omega
