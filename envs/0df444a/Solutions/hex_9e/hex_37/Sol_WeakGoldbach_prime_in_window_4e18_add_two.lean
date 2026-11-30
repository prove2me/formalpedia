-- Prove2me | solution 1 for WeakGoldbach.prime_in_window_4e18_add_two
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T01:46:10.285052+00:00
-- url     : https://prove2.me/submissions/0b7882c9-b867-4961-80be-224c74f71ac6

import Mathlib
import Theorems.hex_93.hex_d3.Thm_WeakGoldbach_prime_in_4e18_window_to_8875e30

theorem solution (n : ℕ) (hodd : Odd n)
    (hlo : 4 * 10 ^ 18 + 5 ≤ n) (hhi : n ≤ 8875694145621773516800000000000) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 ≤ n - p ∧ n - p ≤ 4 * 10 ^ 18 + 2 := by
  -- Shift the window: x = n - (4·10¹⁸ + 3), so (x, x + 4·10¹⁸) = (n - 4·10¹⁸ - 3, n - 3).
  obtain ⟨p, hxp, hpx, hp⟩ :=
    WeakGoldbach.prime_in_4e18_window_to_8875e30 (n - (4 * 10 ^ 18 + 3)) (by omega)
  exact ⟨p, hp, by omega, by omega⟩
