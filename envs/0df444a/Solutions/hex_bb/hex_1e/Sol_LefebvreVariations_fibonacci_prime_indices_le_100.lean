-- Prove2me | solution 1 for LefebvreVariations.fibonacci_prime_indices_le_100
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T18:16:45.986696+00:00
-- url     : https://prove2.me/submissions/bd365aa5-1ad5-4184-ab37-faa01235dc82

import Mathlib

set_option maxRecDepth 100000

lemma fib83_prime : Nat.Prime 99194853094755497 := by
  apply lucas_primality _ (3 : ZMod 99194853094755497)
  · norm_num
    reduce_mod_char
  · intro q hq hdvd
    have hfac : 99194853094755497 - 1 = 2 ^ 3 * (13 * (29 * (211 * (421 * 370248451)))) := by
      norm_num
    have eq_of {r : ℕ} (hr : r.Prime) (h : q ∣ r) : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).1 h
    rw [hfac] at hdvd
    rcases (Nat.Prime.dvd_mul hq).1 hdvd with h | h
    · obtain rfl := eq_of Nat.prime_two (hq.dvd_of_dvd_pow h)
      norm_num
      reduce_mod_char
      decide
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · obtain rfl := eq_of (by norm_num) h
      norm_num
      reduce_mod_char
      decide
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · obtain rfl := eq_of (by norm_num) h
      norm_num
      reduce_mod_char
      decide
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · obtain rfl := eq_of (by norm_num) h
      norm_num
      reduce_mod_char
      decide
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · obtain rfl := eq_of (by norm_num) h
      norm_num
      reduce_mod_char
      decide
    · obtain rfl := eq_of (by norm_num) h
      norm_num
      reduce_mod_char
      decide

theorem solution :
    {n : ℕ | n ≤ 100 ∧ Nat.Prime (Nat.fib n)} =
      {3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hp⟩
    interval_cases n
    all_goals try omega
    -- F_94 = F_47 · L_47; its least prime factor is too large for trial division
    all_goals first
      | (rw [show Nat.fib 94 = 2971215073 * 6643838879 by norm_num] at hp
         exact absurd hp (Nat.not_prime_mul (by norm_num) (by norm_num)))
      | norm_num at hp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals refine ⟨by norm_num, ?_⟩
    all_goals first
      | (rw [show Nat.fib 83 = 99194853094755497 by norm_num]; exact fib83_prime)
      | norm_num
