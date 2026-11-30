-- Prove2me | solution 2 for WeakGoldbach.prime_bracket_gap_lt_4e18_upper_range
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:28:17.402101+00:00
-- url     : https://prove2.me/submissions/9db68b06-95da-4992-af78-6f3f2079b39d

import Mathlib
import Theorems.hex_93.hex_d3.Thm_WeakGoldbach_prime_in_4e18_window_to_8875e30
theorem solution (x : Nat) (hxl : Nat.le (105000000000000000000000001) x)
    (hx : Nat.le x (8875694145621773516800000000000 - 4 * 10 ^ 18)) :
    Exists fun p : Nat => Exists fun q : Nat =>
      And (Nat.Prime p) (And (Nat.Prime q) (And (Nat.le p x)
        (And (Nat.lt x q) (Nat.lt (Nat.sub q p) (4 * 10 ^ 18))))) := by
  have hxl' : 2 ≤ x := le_trans (by norm_num) hxl
  have hx' : x ≤ 8875694145621773516800000000000 - 4 * 10 ^ 18 := hx
  -- p is the largest prime at most x; every prime above p is above x
  obtain ⟨p, ⟨hpx, hp⟩, hmax⟩ : ∃ p, (p ≤ x ∧ p.Prime) ∧ ∀ q, q.Prime → p < q → x < q := by
    refine ⟨Nat.findGreatest Nat.Prime x, ⟨Nat.findGreatest_le x,
      Nat.findGreatest_spec hxl' Nat.prime_two⟩, fun q hq hlt => ?_⟩
    by_contra h
    exact absurd (Nat.le_findGreatest (not_lt.1 h) hq) (not_le.2 hlt)
  obtain ⟨q, h1, h2, hq⟩ := WeakGoldbach.prime_in_4e18_window_to_8875e30 p (hpx.trans hx')
  have h3 : q - p < 4 * 10 ^ 18 := by omega
  exact ⟨p, q, hp, hq, hpx, hmax q hq h1, h3⟩
