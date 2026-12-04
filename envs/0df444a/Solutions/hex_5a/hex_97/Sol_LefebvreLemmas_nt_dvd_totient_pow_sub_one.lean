-- Prove2me | solution 1 for LefebvreLemmas.nt_dvd_totient_pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T07:48:44.548583+00:00
-- url     : https://prove2.me/submissions/fbfa08c0-479f-4ce2-bbb1-c9c291181a74

import Mathlib

set_option autoImplicit false

theorem solution (a n : ℕ) (ha : 2 ≤ a) : n ∣ (a ^ n - 1).totient := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set m := a ^ n - 1 with hm
  have hlt : ∀ k, 0 < k → k < n → 0 < a ^ k - 1 ∧ a ^ k - 1 < m := by
    intro k hk hkn
    have h1 : a ^ 1 ≤ a ^ k := Nat.pow_le_pow_right (by omega) hk
    have h2 : a ^ k < a ^ n := Nat.pow_lt_pow_right (by omega) hkn
    simp at h1; omega
  have hpow : ∀ k, ((a : ZMod m) ^ k = 1 ↔ m ∣ a ^ k - 1) := by
    intro k
    have h1 : 1 ≤ a ^ k := Nat.one_le_pow _ _ (by omega)
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [h1]
    exact sub_eq_zero.symm
  have hord : orderOf (a : ZMod m) = n := by
    rw [orderOf_eq_iff hn]
    refine ⟨(hpow n).2 dvd_rfl, fun k hkn hk h => ?_⟩
    have := Nat.le_of_dvd (hlt k hk hkn).1 ((hpow k).1 h)
    have := (hlt k hk hkn).2
    omega
  have hu : IsUnit (a : ZMod m) := IsUnit.of_pow_eq_one ((hpow n).2 dvd_rfl) (by omega)
  have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient hu.unit)
  rwa [← orderOf_units, IsUnit.unit_spec, hord] at h
