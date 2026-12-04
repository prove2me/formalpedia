-- Prove2me | solution 1 for LefebvreLemmas.nt_sum_three_sq_ne_four_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:31:49.915481+00:00
-- url     : https://prove2.me/submissions/fd9dc385-c06e-4807-91e2-13905de43f6c

import Mathlib

set_option autoImplicit false

private lemma sq_mod_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
      x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

private lemma even_of_sq_mod_four (x : ℤ) (h : x ^ 2 % 4 = 0) : 2 ∣ x := by
  have h' : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h' with h' | h' | h' | h' <;> simp [pow_two, Int.mul_emod, h'] at h <;> omega

theorem solution (k m : ℕ) (a b c : ℤ) : a ^ 2 + b ^ 2 + c ^ 2 ≠ 4 ^ k * (8 * m + 7) := by
  induction k generalizing a b c with
  | zero =>
    intro h
    rcases sq_mod_eight a with ha | ha | ha <;> rcases sq_mod_eight b with hb | hb | hb <;>
      rcases sq_mod_eight c with hc | hc | hc <;> simp at h <;> omega
  | succ k ih =>
    intro h
    have h4 : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0 := by
      rw [h, pow_succ]; simp [Int.mul_emod]
    have hsq : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
      intro x; rcases sq_mod_eight x with h | h | h <;> omega
    have ha : 2 ∣ a := even_of_sq_mod_four a (by
      rcases hsq a with h1 | h1 <;> rcases hsq b with h2 | h2 <;> rcases hsq c with h3 | h3 <;> omega)
    have hb : 2 ∣ b := even_of_sq_mod_four b (by
      rcases hsq a with h1 | h1 <;> rcases hsq b with h2 | h2 <;> rcases hsq c with h3 | h3 <;> omega)
    have hc : 2 ∣ c := even_of_sq_mod_four c (by
      rcases hsq a with h1 | h1 <;> rcases hsq b with h2 | h2 <;> rcases hsq c with h3 | h3 <;> omega)
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    obtain ⟨c', rfl⟩ := hc
    apply ih a' b' c'
    have e : (2 * a') ^ 2 + (2 * b') ^ 2 + (2 * c') ^ 2 = 4 * (a' ^ 2 + b' ^ 2 + c' ^ 2) := by ring
    rw [e, pow_succ' (4 : ℤ) k] at h
    linarith
