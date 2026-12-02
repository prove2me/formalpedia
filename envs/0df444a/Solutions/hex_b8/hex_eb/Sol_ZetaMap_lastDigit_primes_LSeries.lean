-- Prove2me | solution 1 for ZetaMap.lastDigit_primes_LSeries
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:44:03.873768+00:00
-- url     : https://prove2.me/submissions/c5b0074f-bc6a-42b5-bc6f-2d31443bca5a

import Mathlib

/-!
# Zeta map: lastDigit_primes_LSeries

Mod-10 specialisations of Mathlib results (Apache 2.0, Mathlib contributors):
Dirichlet characters, L-functions, Euler products, and Dirichlet's theorem.
-/
open Complex DirichletCharacter ArithmeticFunction

namespace ZetaMapLib

theorem one_char10_apply (n : ℕ) :
    (1 : DirichletCharacter ℂ 10) n = if n.Coprime 10 then 1 else 0 := by
  split_ifs with h
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n 10).mpr h)
  · exact MulCharClass.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n 10).mp hu))

theorem primeFactors_ten : (10 : ℕ).primeFactors = {2, 5} := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  rfl

theorem totient_ten : Nat.totient 10 = 4 := by decide

/-- Removing the Euler factors at 2 and 5 from zeta (valid for all s ≠ 1). -/
theorem trivChar10_eq {s : ℂ} (hs : s ≠ 1) :
    LFunctionTrivChar 10 s = (1 - (2 : ℂ) ^ (-s)) * (1 - (5 : ℂ) ^ (-s)) * riemannZeta s := by
  rw [LFunctionTrivChar_eq_mul_riemannZeta hs, primeFactors_ten]
  simp [Finset.prod_insert, Finset.prod_singleton]


theorem coprime10_series {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => if n.Coprime 10 then 1 else 0) s =
      (1 - (2 : ℂ) ^ (-s)) * (1 - (5 : ℂ) ^ (-s)) * riemannZeta s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [LSeries_congr (fun {n} _ => (one_char10_apply n).symm) s,
    ← LFunction_eq_LSeries _ hs, ← LFunctionTrivChar,
    LFunctionTrivChar_eq_mul_riemannZeta hs1, primeFactors_ten]
  simp [Finset.prod_insert]

theorem lastDigit_filter {a : ℕ} (ha : a.Coprime 10) (n : ℕ) :
    (if n % 10 = a % 10 then (1 : ℂ) else 0) =
      (1 / 4) * ∑ χ : DirichletCharacter ℂ 10, χ (a : ZMod 10)⁻¹ * χ n := by
  have hu : IsUnit (a : ZMod 10) := (ZMod.isUnit_iff_coprime a 10).mpr ha
  rw [sum_char_inv_mul_char_eq ℂ hu (n : ZMod 10), totient_ten]
  have key : ((a : ZMod 10) = (n : ZMod 10)) ↔ n % 10 = a % 10 := by
    rw [ZMod.natCast_eq_natCast_iff']; exact eq_comm
  by_cases h : n % 10 = a % 10
  · rw [if_pos h, if_pos (key.mpr h)]; norm_num
  · rw [if_neg h, if_neg (fun h' => h (key.mp h'))]; norm_num

theorem lastDigit_primes_LSeries {a : ℕ} (ha : a.Coprime 10) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => if n % 10 = a % 10 then (Λ n : ℂ) else 0) s =
      -(1 / 4) * ∑ χ : DirichletCharacter ℂ 10,
        χ (a : ZMod 10)⁻¹ * (deriv (LFunction χ) s / LFunction χ s) := by
  have hu : IsUnit (a : ZMod 10) := (ZMod.isUnit_iff_coprime a 10).mpr ha
  have := vonMangoldt.LSeries_residueClass_eq hu hs
  rw [totient_ten] at this
  rw [show -(1 / 4 : ℂ) = -((4 : ℕ) : ℂ)⁻¹ by norm_num, ← this]
  refine LSeries_congr (fun {n} _ => ?_) s
  simp only [vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
    ZMod.natCast_eq_natCast_iff']
  split_ifs <;> simp_all

theorem lastDigit_primes_infinite {a : ℕ} (ha : a.Coprime 10) :
    {p : ℕ | p.Prime ∧ p % 10 = a % 10}.Infinite := by
  have := Nat.infinite_setOfPred_prime_and_modEq (q := 10) (a := a) (by norm_num) ha
  simpa [Nat.ModEq] using this

theorem L_mod10_ne_zero (χ : DirichletCharacter ℂ 10) {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1)
    (hs : 1 ≤ s.re) : LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ hχs hs

theorem primes_to_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ)) s = - deriv riemannZeta s / riemannZeta s :=
  LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

/-- The sieve as an Euler product: primes 2 and 5 removed. -/
theorem sieve_eulerProduct {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (if (p : ℕ) = 2 ∨ (p : ℕ) = 5 then 1 else (1 - (p : ℂ) ^ (-s))⁻¹) =
      LSeries (fun n => if n.Coprime 10 then 1 else 0) s := by
  have hL : LSeries (fun n => if n.Coprime 10 then (1 : ℂ) else 0) s =
      LSeries (fun n => (1 : DirichletCharacter ℂ 10) n) s :=
    LSeries_congr (fun {n} _ => (one_char10_apply n).symm) s
  rw [hL, ← DirichletCharacter.LSeries_eulerProduct_tprod (1 : DirichletCharacter ℂ 10) hs]
  refine tprod_congr (fun p => ?_)
  have hp := p.prop
  rw [one_char10_apply]
  by_cases h : (p : ℕ) = 2 ∨ (p : ℕ) = 5
  · have : ¬ (p : ℕ).Coprime 10 := by
      rcases h with h | h <;> rw [h] <;> decide
    simp [h, this]
  · have : (p : ℕ).Coprime 10 := by
      rw [show (10:ℕ) = 2 * 5 by rfl]
      refine Nat.Coprime.mul_right ?_ ?_
      · exact (Nat.coprime_primes hp Nat.prime_two).mpr (by tauto)
      · exact (Nat.coprime_primes hp (by norm_num)).mpr (by tauto)
    simp [h, this]

end ZetaMapLib

open ZetaMapLib

theorem solution {a : ℕ} (ha : a.Coprime 10) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => if n % 10 = a % 10 then (Λ n : ℂ) else 0) s =
      -(1 / 4) * ∑ χ : DirichletCharacter ℂ 10,
        χ (a : ZMod 10)⁻¹ * (deriv (LFunction χ) s / LFunction χ s) :=
  ZetaMapLib.lastDigit_primes_LSeries ha hs
