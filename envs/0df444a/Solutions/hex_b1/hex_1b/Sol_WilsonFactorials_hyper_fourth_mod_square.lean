-- Prove2me | solution 1 for WilsonFactorials.hyper_fourth_mod_square
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:17:07.470712+00:00
-- url     : https://prove2.me/submissions/a80aa70d-24a6-4ec1-8669-84eea21c1e97

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Finset

namespace Hyperfactorial

/-- H(n) = 1^1 · 2^2 · ... · n^n, with H(0) = 1. -/
def H (n : ℕ) : ℕ := ∏ k ∈ Ico 1 (n + 1), k ^ k

section SquareZero

variable {R : Type*} [CommRing R]

/-- First-order binomial expansion when the increment has square zero. -/
private lemma shift_pow (x y : R) (hy : y ^ 2 = 0) (n : ℕ) :
    (x + y) ^ (n + 1) = x ^ (n + 1) + (n + 1 : ℕ) * x ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x + y), ih]
    push_cast
    calc
      _ = x ^ (n + 1 + 1) + ((n : R) + 1 + 1) * x ^ (n + 1) * y +
          ((n : R) + 1) * x ^ n * y ^ 2 := by ring
      _ = _ := by rw [hy]; ring

private lemma one_add_pow (y : R) (hy : y ^ 2 = 0) (n : ℕ) :
    (1 + y) ^ n = 1 + (n : R) * y := by
  cases n with
  | zero => simp
  | succ n => simpa only [one_pow, mul_one] using shift_pow 1 y hy n

/-- For positive k the linear term in the expansion of (k - p)^k
is exactly -p times k^k. -/
private lemma shift_self {p : ℕ} (hp : (p : R) ^ 2 = 0) {k : ℕ} (hk : 1 ≤ k) :
    ((k : R) - p) ^ k = (k : R) ^ k * (1 - p) := by
  cases k with
  | zero => exact (Nat.not_succ_le_zero _ hk).elim
  | succ n =>
    rw [sub_eq_add_neg, shift_pow _ _ (by rw [neg_sq, hp]) n]
    rw [pow_succ]
    ring

/-- Reflect both factors before multiplying over the interval. -/
private lemma pair {p k : ℕ} (hp : (p : R) ^ 2 = 0) (hk : k ∈ Ico 1 p) :
    ((k : R) ^ k * (1 - p) * ((↑(p - k) : R) ^ (p - k))) ^ 2 =
      ((↑(p - k) : R) ^ p) ^ 2 := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hk
  have he : (k : R) - p = -(↑(p - k) : R) := by
    rw [Nat.cast_sub hu.le, neg_sub]
  rw [← shift_self hp hl, he, mul_pow, pow_right_comm _ k 2,
    neg_sq, pow_right_comm _ 2 k, ← mul_pow, ← pow_add, Nat.add_sub_of_le hu.le]

private lemma reflect_prod (p : ℕ) (f : ℕ → R) :
    (∏ k ∈ Ico 1 p, f (p - k)) = ∏ k ∈ Ico 1 p, f k := by
  simpa using prod_Ico_reflect f 1 (m := p) (n := p) (Nat.le_succ p)

private lemma reflected_product {p : ℕ} (hp : (p : R) ^ 2 = 0) :
    (∏ k ∈ Ico 1 p, (k : R) ^ k) ^ 4 * ((1 - (p : R)) ^ (p - 1)) ^ 2 =
      ((∏ k ∈ Ico 1 p, (k : R)) ^ p) ^ 2 := by
  have h := prod_congr (s₁ := Ico 1 p) rfl (fun k hk => pair hp hk)
  rw [prod_pow, prod_mul_distrib, prod_mul_distrib, prod_const, Nat.card_Ico,
    reflect_prod p (fun k => (k : R) ^ k), prod_pow, prod_pow,
    reflect_prod p (fun k => (k : R))] at h
  exact Eq.trans (by ring) h

end SquareZero

/-- Raising the factorial to the p-th power makes the error in Wilson's theorem
divisible by p². -/
private lemma wilson_lift {p : ℕ} (hp : p.Prime) (hz : (p : ZMod (p ^ 2)) ^ 2 = 0) :
    ((∏ k ∈ Ico 1 p, (k : ZMod (p ^ 2))) ^ p) ^ 2 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let F : ℕ := ∏ k ∈ Ico 1 p, k
  have hd : p ∣ F + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
    dsimp [F]
    rw [prod_natCast, ZMod.prod_Ico_one_prime, neg_add_cancel]
  obtain ⟨q, hq⟩ := hd
  have hF : (F : ZMod (p ^ 2)) = -1 + p * (q : ZMod (p ^ 2)) := by
    have hc := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hc
    rw [← hc]
    ring
  have hpow : (F : ZMod (p ^ 2)) ^ p = (-1 : ZMod (p ^ 2)) ^ p := by
    have hsq : ((p : ZMod (p ^ 2)) * q) ^ 2 = 0 := by rw [mul_pow, hz, zero_mul]
    have h := shift_pow (-1) _ hsq (p - 1)
    rw [Nat.sub_add_cancel hp.one_le] at h
    rw [hF, h, show (p : ZMod (p ^ 2)) * (-1) ^ (p - 1) * (p * (q : ZMod (p ^ 2))) =
        (p : ZMod (p ^ 2)) ^ 2 * (-1) ^ (p - 1) * q by ring, hz]
    simp
  rw [← prod_natCast]
  change ((F : ZMod (p ^ 2)) ^ p) ^ 2 = 1
  rw [hpow, pow_right_comm, neg_sq, one_pow, one_pow]

/-- Fourth power of H(p - 1) in the residue ring. This includes p = 2. -/
theorem fourth_power_zmod {p : ℕ} (hp : p.Prime) :
    (H (p - 1) : ZMod (p ^ 2)) ^ 4 = 1 - 2 * (p : ZMod (p ^ 2)) := by
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have h := reflected_product hz
  have hshift : (1 - (p : ZMod (p ^ 2))) ^ (p - 1) = 1 + p := by
    rw [sub_eq_add_neg, one_add_pow _ (by rw [neg_sq, hz]),
      Nat.cast_sub hp.one_le, Nat.cast_one]
    calc
      _ = 1 + (p : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)) ^ 2 := by ring
      _ = _ := by rw [hz, sub_zero]
  have hinv : (1 + (p : ZMod (p ^ 2))) ^ 2 * (1 - 2 * (p : ZMod (p ^ 2))) = 1 := by
    calc
      _ = 1 - (p : ZMod (p ^ 2)) ^ 2 * (3 + 2 * p) := by ring
      _ = _ := by rw [hz, zero_mul, sub_zero]
  rw [hshift, wilson_lift hp hz] at h
  unfold H
  rw [Nat.sub_add_cancel hp.one_le, prod_natCast]
  simp only [Nat.cast_pow]
  exact left_inv_eq_right_inv h hinv

/-- Theorem 1. Integer congruence, so the right-hand side can be negative. -/
theorem fourth_power_mod_square {p : ℕ} (hp : p.Prime) :
    (H (p - 1) : ℤ) ^ 4 ≡ 1 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact fourth_power_zmod hp

end Hyperfactorial

theorem solution (p : ℕ) (hp : p.Prime) :
    (WilsonFactorials.hyperFactorial (p - 1) : ℤ)^4 ≡ 1 - 2 * (p : ℤ) [ZMOD (p : ℤ)^2] := by
  simpa only [Hyperfactorial.H, Ico_add_one_right_eq_Icc, WilsonFactorials.hyperFactorial]
    using Hyperfactorial.fourth_power_mod_square hp
