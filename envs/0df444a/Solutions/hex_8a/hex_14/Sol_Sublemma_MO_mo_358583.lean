-- Prove2me | solution 1 for Sublemma.MO.mo_358583
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:12.094321+00:00
-- url     : https://prove2.me/submissions/40566ef1-4cab-471a-84a9-bf54665abd8b

import Mathlib

set_option autoImplicit false

namespace Problem.Aux

lemma hx (q r c : ℕ) (h : r * r = 24 * c + 1) (hr : r < 24) :
    ((24 * q + r) ^ 2 - 1) / 24 - (24 * q + r) * ((24 * q + r) / 24) = q * r + c := by
  have e : (24 * q + r) ^ 2 = 24 * (24 * (q * q) + 2 * (q * r) + c) + 1 := by
    nlinarith [h]
  have e2 : ((24 * q + r) ^ 2 - 1) / 24 = 24 * (q * q) + 2 * (q * r) + c := by
    rw [e, Nat.add_sub_cancel]; exact Nat.mul_div_cancel_left _ (by norm_num)
  have e3 : (24 * q + r) / 24 = q := by omega
  have e4 : (24 * q + r) * q = 24 * (q * q) + q * r := by ring
  rw [e2, e3, e4]; omega

lemma core (p q r c : ℕ) (hp : p = 24 * q + r) (h : r * r = 24 * c + 1) (hr1 : 1 ≤ r)
    (hr : r < 24) (hp5 : 5 ≤ p) (hpr : p.Prime) :
    1 ≤ q * r + c ∧ q * r + c ≤ p - 1 ∧ p ∣ 24 * (q * r + c) + 1 ∧
      ∀ y : ℕ, 1 ≤ y → y < q * r + c → ¬ p ∣ 24 * y + 1 := by
  subst hp
  have hc : c < r := by nlinarith
  have hqr : q * r ≤ 23 * q := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h1 : r = 1
    · subst h1; nlinarith
    · have : 2 ≤ r := by omega
      have : 1 ≤ c := by nlinarith
      omega
  · omega
  · exact ⟨r, by nlinarith⟩
  · intro y hy1 hy hdiv
    have hd2 : (24 * q + r) ∣ 24 * (q * r + c) + 1 := ⟨r, by nlinarith⟩
    have hd3 : (24 * q + r) ∣ 24 * ((q * r + c) - y) := by
      have := Nat.dvd_sub hd2 hdiv
      have e : 24 * (q * r + c) + 1 - (24 * y + 1) = 24 * ((q * r + c) - y) := by omega
      rwa [e] at this
    rcases (Nat.Prime.dvd_mul hpr).1 hd3 with h24 | hxy
    · have hle := Nat.le_of_dvd (by norm_num) h24
      generalize 24 * q + r = P at *
      interval_cases P <;> omega
    · have := Nat.le_of_dvd (by omega) hxy
      omega

end Problem.Aux

open Problem

theorem solution : ∀ p : ℕ, p.Prime → 5 ≤ p →
    let x := (p ^ 2 - 1) / 24 - p * (p / 24)
    1 ≤ x ∧ x ≤ p - 1 ∧ p ∣ 24 * x + 1 ∧ ∀ y : ℕ, 1 ≤ y → y < x → ¬ p ∣ 24 * y + 1 := by
  intro p hp h5
  intro x
  have h2 : ¬ 2 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
  have h3 : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  obtain ⟨q, r, hp24, hr⟩ : ∃ q r, p = 24 * q + r ∧ r < 24 := ⟨p / 24, p % 24, by omega, by omega⟩
  obtain ⟨c, hc, hr1⟩ : ∃ c, r * r = 24 * c + 1 ∧ 1 ≤ r := by
    refine ⟨(r * r - 1) / 24, ?_, ?_⟩ <;> interval_cases r <;> omega
  have hxe : x = q * r + c := by
    simp only [x]; rw [hp24]; exact Aux.hx q r c hc hr
  rw [hxe]
  exact Aux.core p q r c hp24 hc hr1 hr h5 hp
