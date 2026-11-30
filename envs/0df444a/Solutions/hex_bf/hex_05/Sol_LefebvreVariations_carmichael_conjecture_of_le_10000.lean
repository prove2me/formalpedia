-- Prove2me | solution 1 for LefebvreVariations.carmichael_conjecture_of_le_10000
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T13:51:49.033022+00:00
-- url     : https://prove2.me/submissions/71441a00-6f88-49fa-aae3-23e9ce06a842

import Mathlib.Data.Nat.Totient

set_option autoImplicit false

theorem solution :
    ∀ n : ℕ, 0 < n → n ≤ 10000 → ∃ m : ℕ, m ≠ n ∧ Nat.totient m = Nat.totient n := by
  intro n hn hle
  by_contra hnone
  have unique (m : ℕ) (heq : m.totient = n.totient) : m = n := by
    by_contra hne
    exact hnone ⟨m, hne, heq⟩
  have scale {d k : ℕ} (hd : 0 < d) (hdk : d ∣ k) :
      (d * k).totient = d * k.totient := by
    have h := Nat.totient_gcd_mul_totient_mul d k
    rw [Nat.gcd_eq_left hdk, mul_assoc] at h
    simpa [(Nat.totient_pos.mpr hd).ne', mul_comm] using h
  have step (d : ℕ) (hd : 0 < d) (hp : (d + 1).Prime) (hsq : d * d ∣ n) :
      (d + 1) * (d + 1) ∣ n := by
    have hpn : d + 1 ∣ n := by
      by_contra hnot
      obtain ⟨j, hj⟩ := hsq
      let k := d * j
      have hnk : n = d * k := by simpa only [mul_assoc] using hj
      have hk : k ≠ 0 := by
        intro hz
        rw [hnk, hz, mul_zero] at hn
        exact (Nat.lt_irrefl _ hn)
      have hpk : ¬ d + 1 ∣ k := fun h => hnot (hnk ▸ dvd_mul_of_dvd_right h d)
      have heq := unique ((d + 1) * k) (calc
        ((d + 1) * k).totient = d * k.totient := by
          simpa using Nat.totient_mul_of_prime_of_not_dvd hp hpk
        _ = n.totient := by rw [hnk, scale hd (dvd_mul_right d j)])
      rw [add_mul, one_mul, hnk] at heq
      omega
    obtain ⟨k, hnk⟩ := hpn
    by_cases hpk : d + 1 ∣ k
    · rw [hnk]
      exact Nat.mul_dvd_mul_left _ hpk
    · have hcop : d.Coprime (d + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      have hdk : d ∣ k := hcop.dvd_of_dvd_mul_left (hnk ▸ (dvd_mul_right d d).trans hsq)
      have heq := unique (d * k) (calc
        (d * k).totient = d * k.totient := scale hd hdk
        _ = n.totient := by rw [hnk, Nat.totient_mul_of_prime_of_not_dvd hp hpk]; simp)
      have hk : k ≠ 0 := by
        intro hz
        rw [hnk, hz, mul_zero] at hn
        exact (Nat.lt_irrefl _ hn)
      rw [hnk, add_mul, one_mul] at heq
      omega
  have h4 : 4 ∣ n := step 1 (by decide) (by decide) (one_dvd _)
  have h9 : 9 ∣ n := step 2 (by decide) (by decide) h4
  have h36 : 36 ∣ n := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h4 h9
  have h49 : 49 ∣ n := step 6 (by decide) (by decide) h36
  have h1764 : 1764 ∣ n := (show Nat.Coprime 36 49 by decide).mul_dvd_of_dvd_of_dvd h36 h49
  have h1849 : 1849 ∣ n := step 42 (by decide) (by decide) h1764
  have hlarge := (show Nat.Coprime 1764 1849 by decide).mul_dvd_of_dvd_of_dvd h1764 h1849
  have := Nat.le_of_dvd hn hlarge
  omega

#print axioms solution
