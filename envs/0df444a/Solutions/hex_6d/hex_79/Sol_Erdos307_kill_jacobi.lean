-- Prove2me | solution 1 for Erdos307.kill_jacobi
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:55:20.041241+00:00
-- url     : https://prove2.me/submissions/389a3d57-a522-4113-8cf9-78cb123d6fd5

import Mathlib
import Definitions.hex_24.hex_2e.Def_E307_Basic
import Theorems.hex_73.hex_d8.Thm_Erdos307_kill_prime

open Erdos307
open Finset
theorem solution {d : ℕ} {α M' : ℤ} (hdvd : (d : ℤ) ∣ α) (hJ : jacobiSym M' d = -1)
    (r : ℤ) : ¬ IsSquare (r * α + M') := by
  obtain ⟨ℓ, hℓ, hℓd, hℓJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  refine kill_prime (ℓ := ℓ) ((Int.natCast_dvd_natCast.2 hℓd).trans hdvd) ?_ r
  rw [← legendreSym.eq_neg_one_iff, jacobiSym.legendreSym.to_jacobiSym]
  exact hℓJ
