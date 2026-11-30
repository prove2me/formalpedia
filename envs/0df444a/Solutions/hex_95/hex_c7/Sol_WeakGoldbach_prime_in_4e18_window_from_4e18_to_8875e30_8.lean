-- Prove2me | solution 8 for WeakGoldbach.prime_in_4e18_window_from_4e18_to_8875e30
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:28:14.324478+00:00
-- url     : https://prove2.me/submissions/cd6a84c8-0b21-4ded-93ab-b636c372e52d

import Mathlib
import Theorems.hex_93.hex_d3.Thm_WeakGoldbach_prime_in_4e18_window_to_8875e30
theorem solution (x : ℕ) (hxl : 4 * 10 ^ 18 ≤ x)
    (hx : x ≤ 8875694145621773516800000000000 - 4 * 10 ^ 18) :
    ∃ p : ℕ, x < p ∧ p < x + 4 * 10 ^ 18 ∧ Nat.Prime p :=
  WeakGoldbach.prime_in_4e18_window_to_8875e30 x hx
