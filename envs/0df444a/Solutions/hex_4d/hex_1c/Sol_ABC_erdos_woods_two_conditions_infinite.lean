-- Prove2me | solution 1 for ABC.erdos_woods_two_conditions_infinite
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T09:47:58.096858+00:00
-- url     : https://prove2.me/submissions/d1642f5e-aa51-47be-a34f-ca1521ba40e1

import Mathlib

set_option autoImplicit false

theorem solution :
    ∀ M : ℕ, ∃ a d : ℕ, M ≤ a ∧ 1 ≤ d ∧
      ∀ i : Fin 2, ∀ p : ℕ, Nat.Prime p → (p ∣ a + (i : ℕ) ↔ p ∣ a + d + (i : ℕ)) := by
  intro M
  set a : ℕ := 2 ^ (M + 2) - 2 with hadef
  set d : ℕ := a * (a + 1) with hddef
  have hA4 : 4 ≤ 2 ^ (M + 2) := by
    have h : (2:ℕ) ^ 2 ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using h
  have hM : M + 2 ≤ 2 ^ (M + 2) := le_of_lt (Nat.lt_two_pow_self : M + 2 < 2 ^ (M + 2))
  have hage2 : 2 ≤ a := by omega
  have hMle : M ≤ a := by omega
  have hEven : 2 * (2 ^ (M + 1) - 1) = a := by
    have hpow : (2:ℕ) ^ (M + 2) = 2 * 2 ^ (M + 1) := by
      rw [show M + 2 = M + 1 + 1 by omega, pow_succ]
      ring
    rw [hadef, hpow, Nat.mul_sub_left_distrib, mul_one]
  have hdpos : 1 ≤ d := by
    have : 1 ≤ a * (a + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    simpa [hddef] using this
  refine ⟨a, d, hMle, hdpos, ?_⟩
  have ha2 : a + 2 = 2 ^ (M + 2) := by omega
  have hd1 : a + d = a * (a + 2) := by
    rw [hddef]; ring
  have hd2 : a + d + 1 = (a + 1) * (a + 1) := by
    rw [hddef]; ring
  have hkey1 : ∀ p : ℕ, Nat.Prime p → (p ∣ a ↔ p ∣ a * (a + 2)) := by
    intro p hp
    constructor
    · intro h
      exact dvd_mul_of_dvd_left h _
    · intro h
      rcases hp.dvd_mul.mp h with h' | h'
      · exact h'
      · have h2 : p ∣ 2 ^ (M + 2) := by rwa [← ha2]
        have hp2 : p = 2 := by
          have : p ∣ 2 := hp.dvd_of_dvd_pow h2
          rcases (Nat.dvd_prime Nat.prime_two).1 this with h'' | h''
          · exact absurd h'' hp.ne_one
          · exact h''
        subst hp2
        exact ⟨2 ^ (M + 1) - 1, hEven.symm⟩
  have hkey2 : ∀ p : ℕ, Nat.Prime p → (p ∣ a + 1 ↔ p ∣ (a + 1) * (a + 1)) := by
    intro p hp
    exact ⟨fun h => dvd_mul_of_dvd_left h _,
           fun h => hp.dvd_of_dvd_pow (by rwa [pow_two])⟩
  intro i p hp
  fin_cases i
  · simpa [hd1] using hkey1 p hp
  · simpa [hd2] using hkey2 p hp
