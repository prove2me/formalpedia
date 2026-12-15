-- Prove2me | solution 1 for WilsonFactorials.reflection
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:11:42.794859+00:00
-- url     : https://prove2.me/submissions/cd0ff616-bf78-489f-bd2b-d75b9374f371

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Nat Finset

theorem solution {p : ℕ} [Fact p.Prime] (a b : ℕ) (h : a + b + 1 = p) :
    (a ! : ZMod p) * (b ! : ZMod p) = (-1 : ZMod p) ^ (a + 1) := by
  induction a generalizing b with
  | zero =>
    have hb : b = p - 1 := by omega
    simp [hb, ZMod.wilsons_lemma]
  | succ a ih =>
    have prev := ih (b + 1) (by omega)
    have neg : ((b + 1 : ℕ) : ZMod p) = -((a + 1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show b + 1 + (a + 1) = p by omega, ZMod.natCast_self]
    rw [factorial_succ b, Nat.cast_mul, neg] at prev
    rw [factorial_succ a, Nat.cast_mul, pow_succ _ (a + 1), ← prev]
    ring
