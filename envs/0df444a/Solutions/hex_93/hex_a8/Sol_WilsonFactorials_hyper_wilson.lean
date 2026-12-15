-- Prove2me | solution 1 for WilsonFactorials.hyper_wilson
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:12:45.932131+00:00
-- url     : https://prove2.me/submissions/61561f4c-b5a2-46a8-a0c4-924fa5947389

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials
import Theorems.hex_9a.hex_4a.Thm_WilsonFactorials_reflection
import Theorems.hex_4f.hex_f8.Thm_WilsonFactorials_super_wilson
import Theorems.hex_f5.hex_4d.Thm_WilsonFactorials_hyper_mul_super

open Nat Finset

private lemma double_sq {p : ℕ} [Fact p.Prime] (m : ℕ) (h : 2 * m + 1 = p) :
    (doubleFactorial (2 * m) : ZMod p) ^ 2 = (-1 : ZMod p) ^ (m + 1) := by
  have two : (2 : ZMod p) ≠ 0 := by
    have hp := (Fact.out : p.Prime).two_le
    have lt : 2 < p := by omega
    rw [← Nat.cast_two (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) lt
  rw [doubleFactorial_two_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_pow, ← pow_mul, mul_comm m 2, show 2 * m = p - 1 by omega,
    ZMod.pow_card_sub_one_eq_one two, one_mul, sq, WilsonFactorials.reflection m m (by omega)]

theorem solution (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    (WilsonFactorials.hyperFactorial (p - 1) : ZMod p) =
      (-1 : ZMod p) ^ ((p - 1) / 2) * (doubleFactorial (p - 1) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := ho
  have hd := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (WilsonFactorials.super_wilson p hp)
  have prod := congrArg (fun x : ℕ => (x : ZMod p)) (WilsonFactorials.hyper_mul_super (p - 1))
  have hp2 := hp.two_le
  simp only [Nat.cast_mul, Nat.cast_pow, hd, show p - 1 + 1 = p by omega,
    ZMod.wilsons_lemma, ZMod.pow_card] at prod
  rw [show p - 1 = 2 * m by omega] at prod ⊢
  have nz : (doubleFactorial (2 * m) : ZMod p) ≠ 0 := by
    intro he
    rw [he, mul_zero] at prod
    exact neg_ne_zero.mpr one_ne_zero prod.symm
  apply mul_right_cancel₀ nz
  rw [prod, show 2 * m / 2 = m by omega, mul_assoc, ← sq, double_sq m hm.symm,
    pow_succ, ← mul_assoc, ← mul_pow]
  simp
