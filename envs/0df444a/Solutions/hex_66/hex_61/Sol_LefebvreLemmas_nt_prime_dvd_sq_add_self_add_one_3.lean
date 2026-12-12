-- Prove2me | solution 3 for LefebvreLemmas.nt_prime_dvd_sq_add_self_add_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T00:58:39.634352+00:00
-- url     : https://prove2.me/submissions/a8eecf02-1e1a-4852-be51-7e8aed7eb3d9

import Mathlib

set_option autoImplicit false

theorem solution (p n : ℕ) (hp : p.Prime) (h : p ∣ n ^ 2 + n + 1) : p = 3 ∨ p % 3 = 1 := by
  have := Fact.mk hp
  have hx : ((n : ZMod p)) ^ 2 + n + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ p).2 h
    push_cast at this; exact this
  have h3 : ((n : ZMod p)) ^ 3 = 1 := by linear_combination ((n : ZMod p) - 1) * hx
  by_cases h1 : (n : ZMod p) = 1
  · left
    rw [h1] at hx
    have : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hx
    rw [ZMod.natCast_eq_zero_iff] at this
    exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this)
  · right
    have hord : orderOf (n : ZMod p) = 3 := orderOf_eq_prime h3 h1
    have h0 : (n : ZMod p) ≠ 0 := by
      intro e; rw [e] at h3; simp at h3
    have hd : 3 ∣ p - 1 := by rw [← hord]; exact ZMod.orderOf_dvd_card_sub_one h0
    have := hp.two_le
    omega
