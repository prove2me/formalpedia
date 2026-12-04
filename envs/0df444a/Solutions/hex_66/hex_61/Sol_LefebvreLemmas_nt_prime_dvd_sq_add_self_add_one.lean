-- Prove2me | solution 1 for LefebvreLemmas.nt_prime_dvd_sq_add_self_add_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:56:51.359099+00:00
-- url     : https://prove2.me/submissions/d17f29ec-d4b7-4fdd-8785-46d65e052b1b

import Mathlib

set_option autoImplicit false
theorem solution (p n : ℕ) (hp : p.Prime) (h : p ∣ n ^ 2 + n + 1) : p = 3 ∨ p % 3 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at hz
  by_cases he : (n : ZMod p) = 1
  · left
    have ht : ((3 : ℕ) : ZMod p) = 0 := by
      rw [he] at hz
      push_cast
      linear_combination hz
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff _ _).1 ht)
  · right
    have h3 : (n : ZMod p) ^ 3 = 1 := by linear_combination ((n : ZMod p) - 1) * hz
    have h0 : (n : ZMod p) ≠ 0 := by intro ha; simp [ha] at h3
    have hd := ZMod.orderOf_dvd_card_sub_one h0
    rw [orderOf_eq_prime h3 he] at hd
    have := hp.two_le
    omega
