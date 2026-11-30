-- Prove2me | solution 1 for LefebvreVariations.fermat_prime_conjecture_of_le_eleven
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T13:56:32.655925+00:00
-- url     : https://prove2.me/submissions/670467d7-5129-4231-a045-de22c2a52677

import Mathlib

lemma notprime_of_factor (N d : ℕ) (h1 : 2 ≤ d) (h2 : d < N) (h3 : N % d = 0) : ¬ Nat.Prime N :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h3) h1 h2

theorem solution :
    {n : ℕ | n ≤ 11 ∧ Nat.Prime (2 ^ (2 ^ n) + 1)} = {0, 1, 2, 3, 4} := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hp⟩
    interval_cases n <;> simp_all
    · exact notprime_of_factor _ 641 (by norm_num) (by decide +kernel) (by decide +kernel) hp
    · exact notprime_of_factor _ 274177 (by norm_num) (by decide +kernel) (by decide +kernel) hp
    · exact notprime_of_factor _ 59649589127497217 (by norm_num) (by decide +kernel) (by decide +kernel) hp
    · exact notprime_of_factor _ 1238926361552897 (by norm_num) (by decide +kernel) (by decide +kernel) hp
    · exact notprime_of_factor _ 2424833 (by norm_num) (by decide +kernel) (by decide +kernel) hp
    · exact notprime_of_factor _ 45592577 (by norm_num) (by decide +kernel) (by decide +kernel) hp
    · exact notprime_of_factor _ 319489 (by norm_num) (by decide +kernel) (by decide +kernel) hp
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num
