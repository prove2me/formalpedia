-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.hasDivisorIn_true_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:56:20.97104+00:00
-- url     : https://prove2.me/submissions/f5f55138-c6aa-44bb-b442-e14e3a5bf925

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n d fuel : Nat) (hd : 2 ≤ d)
    (hfuel : n < d + fuel) :
    hasDivisorIn n d fuel = true ↔ ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [hasDivisorIn]
    constructor
    · intro h; contradiction
    · rintro ⟨k, hdk, hk2, _⟩
      have : k ≤ k * k := Nat.le_mul_self k
      omega
  | succ fuel ih =>
    simp only [hasDivisorIn]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte]
      constructor
      · intro h; contradiction
      · rintro ⟨k, hdk, hk2, _⟩
        have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
    · simp only [hgt, ↓reduceIte]
      by_cases hdvd : (n % d == 0) = true
      · simp only [hdvd, ↓reduceIte, true_iff]
        exact ⟨d, Nat.le_refl d, Nat.le_of_not_lt hgt, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdvd)⟩
      · simp only [hdvd, Bool.false_eq_true, ↓reduceIte]
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · rintro ⟨k, hk1, hk2, hk3⟩
          exact ⟨k, by omega, hk2, hk3⟩
        · rintro ⟨k, hdk, hk2, hk3⟩
          by_cases hkeq : k = d
          · subst hkeq
            have hmod : (n % k == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hk3)
            exact absurd hmod hdvd
          · exact ⟨k, by omega, hk2, hk3⟩
