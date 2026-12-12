-- Prove2me | solution 2 for LefebvreLemmas.nt_prime_dvd_cyclotomic_twelve
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T00:57:57.333655+00:00
-- url     : https://prove2.me/submissions/aca3bba6-0955-4964-8181-1576989f039d

import Mathlib

set_option autoImplicit false

theorem solution (p : ℕ) (n : ℤ) (hp : p.Prime) (h : (p : ℤ) ∣ n ^ 4 - n ^ 2 + 1) : p % 12 = 1 := by
  have := Fact.mk hp
  set x : ZMod p := (n : ZMod p) with hxdef
  have hx : x ^ 4 - x ^ 2 + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
    push_cast at this; exact this
  have h6 : x ^ 6 = -1 := by linear_combination (x ^ 2 + 1) * hx
  have h12 : x ^ 12 = 1 := by linear_combination (x ^ 6 - 1) * h6
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : (n ^ 4 - n ^ 2 + 1) % 2 = 1 := by
      have : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases this with h | h <;> simp [pow_succ, Int.add_emod, Int.sub_emod, Int.mul_emod, h]
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    have : (n ^ 4 - n ^ 2 + 1) % 3 = 1 := by
      have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases this with h | h | h <;> simp [pow_succ, Int.add_emod, Int.sub_emod, Int.mul_emod, h]
    omega
  have hcast : ∀ m : ℕ, m.Prime → m ≠ p → ((m : ℕ) : ZMod p) ≠ 0 := by
    intro m hm hne e
    rw [ZMod.natCast_eq_zero_iff] at e
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hm).1 e).symm
  have h6ne : ¬ orderOf x ∣ 6 := by
    intro hd
    have : x ^ 6 = 1 := orderOf_dvd_iff_pow_eq_one.1 hd
    apply hcast 2 Nat.prime_two (Ne.symm hp2)
    push_cast; linear_combination h6 - this
  have h4ne : ¬ orderOf x ∣ 4 := by
    intro hd
    have h4 : x ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.1 hd
    have hx2 : x ^ 2 = 2 := by linear_combination h4 - hx
    apply hcast 3 Nat.prime_three (Ne.symm hp3)
    push_cast; linear_combination h4 - (x ^ 2 + 2) * hx2
  have hd12 : orderOf x ∣ 12 := orderOf_dvd_of_pow_eq_one h12
  have hord : orderOf x = 12 := by
    have hmem : orderOf x ∈ Nat.divisors 12 := Nat.mem_divisors.2 ⟨hd12, by norm_num⟩
    have : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
    rw [this] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h <;> rw [h] at h6ne h4ne ⊢ <;>
      first | exact absurd (by decide) h6ne | exact absurd (by decide) h4ne
  have h0 : x ≠ 0 := by
    intro e; rw [e] at h12; simp at h12
  have hd : 12 ∣ p - 1 := by rw [← hord]; exact ZMod.orderOf_dvd_card_sub_one h0
  have := hp.two_le
  omega
