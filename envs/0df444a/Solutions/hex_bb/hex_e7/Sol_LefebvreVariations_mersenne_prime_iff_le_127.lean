-- Prove2me | solution 1 for LefebvreVariations.mersenne_prime_iff_le_127
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:21:58.160732+00:00
-- url     : https://prove2.me/submissions/809f0689-43e1-4c06-ac21-8248f5c926c7

import Mathlib

theorem solution (p : ℕ) (hp : p ≤ 127) :
    (mersenne p).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127} : Finset ℕ) := by
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ 3 ≤ p by omega) with rfl | rfl | rfl | h3
  · simp [mersenne, Nat.not_prime_zero, Nat.not_prime_one]
  · simp [mersenne, Nat.not_prime_zero, Nat.not_prime_one]
  · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num; decide
  interval_cases p <;>
    first
    | exact iff_of_true (lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)) (by decide)
    | exact iff_of_false (fun h => by
        have := lucas_lehmer_necessity _ (by norm_num) h
        norm_num at this) (by decide)
