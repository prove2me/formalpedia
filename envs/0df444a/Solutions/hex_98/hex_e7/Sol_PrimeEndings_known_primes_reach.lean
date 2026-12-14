-- Prove2me | solution 1 for PrimeEndings.known_primes_reach
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T06:06:45.062184+00:00
-- url     : https://prove2.me/submissions/2aaa0e19-2ce9-4635-b360-6d6b22c0cfbe

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib
set_option autoImplicit false

open PrimeEndings

namespace PrimeEndings

theorem known_primes_reach_core (Y n : ℕ) (hn : 1 < n) (hY : n < (Y + 1) * (Y + 1))
    (h : ∀ p, p.Prime → p ≤ Y → ¬ p ∣ n) : n.Prime := by
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hle : n.minFac ≤ Y := by
    by_contra hgt
    have hY1 : Y + 1 ≤ n.minFac := by omega
    nlinarith
  exact h n.minFac (Nat.minFac_prime (by omega)) hle (Nat.minFac_dvd n)

end PrimeEndings

open PrimeEndings in
theorem solution (Y n : ℕ) (hn : 1 < n) (hY : n < (Y + 1) * (Y + 1))
    (h : ∀ p, p.Prime → p ≤ Y → ¬ p ∣ n) : n.Prime := by
  first
  | exact PrimeEndings.known_primes_reach_core Y n hn hY h
