-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a318509
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:40.299908+00:00
-- url     : https://prove2.me/submissions/42ef28d4-c0df-402d-94d0-5503234a4a93

import Mathlib
import Definitions.hex_22.hex_b9.Def_Sublemma_Rem_oeis_a318509

set_option autoImplicit false

open Problem

open Problem

-- Same argument as the merged proof by @caa1982: stern n is even iff 3 divides n, so the
-- 2-adic valuation of the product over the prime factors counts the factors equal to 3.
theorem stern_par (n : ℕ) : stern n % 2 = (n % 3 + 1) / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 => simp [stern]
    | n + 3 =>
      have := ih ((n + 1 + 2) / 2) (by omega)
      have := ih ((n + 1 + 2) / 2 + 1) (by omega)
      have : (n + 3) / 2 % 3 = 0 ∨ (n + 3) / 2 % 3 = 1 ∨ (n + 3) / 2 % 3 = 2 := by omega
      rw [stern]; split_ifs <;> omega

theorem v2_list (L : List ℕ) (hL : ∀ p ∈ L, p.Prime) :
    padicValNat 2 (L.map stern).prod = L.count 3 ∧ 0 < (L.map stern).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := hL p (by simp)
    obtain ⟨ih1, ih2⟩ := ih (fun q hq => hL q (by simp [hq]))
    simp only [List.map_cons, List.prod_cons, List.count_cons]
    by_cases h3 : p = 3
    · subst h3
      have : stern 3 = 2 := by rw [stern]; simp [stern]
      simp [this, ih2.ne', ih1, ih2]
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).not.mpr (Ne.symm h3)
      have := stern_par p
      have hsp : 0 < stern p := by omega
      rw [padicValNat.mul hsp.ne' ih2.ne', ih1, padicValNat.eq_zero_of_not_dvd (by omega)]
      simp [h3, ih2, hsp]

theorem solution : ∀ n : ℕ, 1 ≤ n → padicValNat 2 (a n) = padicValNat 3 n := by
  intro n hn
  unfold a
  rw [(v2_list n.primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp)).1,
    Nat.primeFactorsList_count_eq, Nat.factorization_def n Nat.prime_three]
