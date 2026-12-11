-- Prove2me | solution 2 for LefebvreLemmas.nt_choose_pred_prime_eq_neg_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-11T17:47:17.218677+00:00
-- url     : https://prove2.me/submissions/57d866ad-04e2-465a-aeba-4bca67eacd60

import Mathlib

set_option autoImplicit false

theorem solution (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k ≤ p - 1) :
    (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := (Fact.out : p.Prime)
    have hk' : k + 1 < p := by have := hp.two_le; omega
    have hpas : (p - 1).choose k + (p - 1).choose (k + 1) = p.choose (k + 1) := by
      have := Nat.choose_succ_succ (p - 1) k
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le] at this
      omega
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hk'
    have h0 : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [← hpas] at h0
    push_cast at h0
    rw [ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0
