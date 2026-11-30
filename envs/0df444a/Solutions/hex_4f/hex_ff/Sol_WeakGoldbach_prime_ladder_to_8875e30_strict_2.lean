-- Prove2me | solution 2 for WeakGoldbach.prime_ladder_to_8875e30_strict
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:28:16.132052+00:00
-- url     : https://prove2.me/submissions/7044daed-79e8-4284-a38d-b806466371aa

import Mathlib
import Theorems.hex_93.hex_d3.Thm_WeakGoldbach_prime_in_4e18_window_to_8875e30
theorem solution :
    ∃ (k : ℕ) (p : ℕ → ℕ),
      (∀ i, i ≤ k → Nat.Prime (p i)) ∧
      p 0 ≤ 4 * 10 ^ 18 ∧
      (∀ i, i < k → p i < p (i + 1) ∧ p (i + 1) < p i + 4 * 10 ^ 18) ∧
      8875694145621773516800000000000 < p k + 4 * 10 ^ 18 := by
  -- the ladder of all primes, stopped at the first one above the bound
  have hmono := Nat.nth_strictMono Nat.infinite_setOf_prime
  have hex : ∃ k, 8875694145621773516800000000000 < Nat.nth Nat.Prime k + 4 * 10 ^ 18 :=
    ⟨8875694145621773516800000000000, lt_of_le_of_lt (hmono.le_apply)
      (Nat.lt_add_of_pos_right (by norm_num))⟩
  classical
  refine ⟨Nat.find hex, Nat.nth Nat.Prime, fun i _ => Nat.prime_nth_prime i, ?_, fun i hi => ?_,
    Nat.find_spec hex⟩
  · rw [Nat.nth_prime_zero_eq_two]; norm_num
  · have hle := Nat.find_min hex hi
    obtain ⟨q, h1, h2, hq⟩ := WeakGoldbach.prime_in_4e18_window_to_8875e30
      (Nat.nth Nat.Prime i) (by omega)
    refine ⟨hmono (Nat.lt_succ_self i), lt_of_le_of_lt ?_ h2⟩
    rw [← Nat.nth_count hq] at h1 ⊢
    exact hmono.monotone (hmono.lt_iff_lt.1 h1)
