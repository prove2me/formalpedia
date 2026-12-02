-- Prove2me | solution 1 for Sierpinski1960.infinitely_many
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:15:20.409442+00:00
-- url     : https://prove2.me/submissions/64c834ae-1f78-499f-aee6-6bfcefde72c3

import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

import Mathlib.FieldTheory.Finite.Basic

open Nat

namespace Sierp1960Work

theorem cofactor_eq : fermatNumber 5 / 641 = 6700417 := by norm_num [fermatNumber]

/-- If `q < k`, `k ≡ 1 (mod q)` and `q ∣ 2^n + 1`, then `k * 2^n + 1` is not prime. -/
theorem not_prime_of_one (k n q : ℕ) (hq2 : 2 ≤ q) (hqk : q < k) (hk : k ≡ 1 [MOD q])
    (hdvd : q ∣ 2 ^ n + 1) : ¬ (k * 2 ^ n + 1).Prime := by
  have hmod : k * 2 ^ n + 1 ≡ 1 * 2 ^ n + 1 [MOD q] := (hk.mul_right _).add_right 1
  have hN : q ∣ k * 2 ^ n + 1 := by
    rw [one_mul] at hmod
    exact (Nat.modEq_zero_iff_dvd.1 (hmod.trans (Nat.modEq_zero_iff_dvd.2 hdvd)))
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hlt : q < k * 2 ^ n + 1 := by nlinarith
  exact Nat.not_prime_of_dvd_of_lt hN hq2 hlt

theorem key_lemma (k : ℕ) (hkp : fermatNumber 5 / 641 < k)
    (h₁ : k ≡ 1 [MOD (2 ^ 32 - 1) * 641])
    (h₂ : (k : ℤ) ≡ -1 [ZMOD ((fermatNumber 5 / 641 : ℕ) : ℤ)]) :
    ∀ n : ℕ, 1 ≤ n → 1 < k * 2 ^ n + 1 ∧ ¬ (k * 2 ^ n + 1).Prime := by
  rw [cofactor_eq] at hkp h₂
  intro n hn
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine ⟨by nlinarith, ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  by_cases ha : a ≤ 4
  · -- divisor `F_a`, which divides `2^32 - 1`
    have hq : 2 ^ (2 ^ a) + 1 ∣ (2 ^ 32 - 1) * 641 ∧ 2 ≤ 2 ^ (2 ^ a) + 1 ∧
        2 ^ (2 ^ a) + 1 < k := by
      interval_cases a <;> refine ⟨by norm_num, by norm_num, by omega⟩
    refine not_prime_of_one k _ _ hq.2.1 hq.2.2 (h₁.of_dvd hq.1) ?_
    rw [pow_mul]
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ a) 1 hb
    simpa only [one_pow] using h
  by_cases ha5 : a = 5
  · subst ha5
    refine not_prime_of_one k _ 641 (by norm_num) (by omega)
      (h₁.of_dvd (dvd_mul_left _ _)) ?_
    have h1 : 641 ∣ 2 ^ 2 ^ 5 + 1 := by norm_num
    refine h1.trans ?_
    rw [pow_mul]
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ 5) 1 hb
    simpa only [one_pow] using h
  · -- `a ≥ 6`: divisor `p = 6700417`, using `k ≡ -1 (mod p)` and `p ∣ 2^64 - 1`
    have ha6 : 6 ≤ a := by omega
    set n := 2 ^ a * b with hn_def
    have hn64 : n = 64 * (2 ^ (a - 6) * b) := by
      rw [hn_def, show a = 6 + (a - 6) by omega, pow_add]
      simp only [show 6 + (a - 6) - 6 = a - 6 by omega]
      ring
    have hk1 : (6700417 : ℤ) ∣ (k : ℤ) + 1 := by
      have := h₂.dvd
      have h' : (6700417 : ℤ) ∣ -((k : ℤ) + 1) := by
        have e : (-1 : ℤ) - (k : ℤ) = -((k : ℤ) + 1) := by ring
        simpa [e] using this
      exact (dvd_neg).1 h'
    have h64 : (6700417 : ℤ) ∣ (2 : ℤ) ^ n - 1 := by
      have hbase : (6700417 : ℤ) ∣ (2 : ℤ) ^ 64 - 1 := by norm_num
      refine hbase.trans ?_
      rw [hn64, pow_mul]
      have h := sub_dvd_pow_sub_pow ((2 : ℤ) ^ 64) 1 (2 ^ (a - 6) * b)
      rwa [one_pow] at h
    have hZ : ((6700417 : ℕ) : ℤ) ∣ ((k * 2 ^ n + 1 : ℕ) : ℤ) := by
      have e : ((k * 2 ^ n + 1 : ℕ) : ℤ) = ((k : ℤ) + 1) * 2 ^ n - ((2 : ℤ) ^ n - 1) := by
        push_cast; ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_left hk1 _) h64
    have hN := Int.natCast_dvd_natCast.1 hZ
    have hlt : 6700417 < k * 2 ^ n + 1 := by nlinarith
    exact Nat.not_prime_of_dvd_of_lt hN (by norm_num) hlt

end Sierp1960Work

open Sierp1960Work

theorem solution :
    {k : ℕ | 0 < k ∧ ∀ n : ℕ, 1 ≤ n → 1 < k * 2 ^ n + 1 ∧ ¬ (k * 2 ^ n + 1).Prime}.Infinite := by
  let f : ℕ → ℕ := fun j => 15511380746462593381 + ((2 ^ 32 - 1) * 641) * (6700417 * j)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro i j hij
    simp only [f] at hij
    have : (2 ^ 32 - 1) * 641 * (6700417 * i) = (2 ^ 32 - 1) * 641 * (6700417 * j) := by
      omega
    have h1 : 6700417 * i = 6700417 * j := Nat.eq_of_mul_eq_mul_left (by norm_num) this
    omega
  · intro j
    refine ⟨by simp [f], key_lemma _ ?_ ?_ ?_⟩
    · rw [cofactor_eq]; simp only [f]; omega
    · simp only [f, Nat.ModEq]
      rw [Nat.add_mul_mod_self_left]
      norm_num
    · rw [cofactor_eq]
      have hd : (6700417 : ℕ) ∣ f j + 1 :=
        ⟨2314987372646 + (2 ^ 32 - 1) * 641 * j, by simp only [f]; ring⟩
      have hZ : ((6700417 : ℕ) : ℤ) ∣ ((f j + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hd
      rw [Int.modEq_iff_dvd]
      have e : (-1 : ℤ) - (f j : ℤ) = -(((f j + 1 : ℕ)) : ℤ) := by push_cast; ring
      rw [e]
      exact_mod_cast (dvd_neg).2 hZ
