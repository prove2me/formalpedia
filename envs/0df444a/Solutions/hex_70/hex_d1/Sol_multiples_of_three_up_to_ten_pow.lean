-- Prove2me | solution 1 for multiples_of_three_up_to_ten_pow
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T09:33:55.259672+00:00
-- url     : https://prove2.me/submissions/ab9376af-ef3f-4b6a-8c21-3b0d3ac62c8a

import Mathlib

theorem ten_pow_mod_three (k : ℕ) : 10 ^ k % 3 = 1 := by
  simp [Nat.pow_mod]

theorem ten_pow_succ_div_three (k : ℕ) : 10 ^ (k + 1) / 3 = 3 + 10 * (10 ^ k / 3) := by
  have h := ten_pow_mod_three k
  rw [pow_succ]
  omega

theorem digits_ten_pow_div_three (k : ℕ) :
    Nat.digits 10 (10 ^ k / 3) = List.replicate k 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ten_pow_succ_div_three, Nat.digits_def' (by norm_num) (by omega)]
    have hmod : (3 + 10 * (10 ^ k / 3)) % 10 = 3 := by omega
    have hdiv : (3 + 10 * (10 ^ k / 3)) / 10 = 10 ^ k / 3 := by omega
    rw [hmod, hdiv, ih, List.replicate_succ]

theorem solution (k : ℕ) :
    ((Finset.Ioc 0 (10 ^ k)).filter (3 ∣ ·)).card = 10 ^ k / 3 ∧
      Nat.digits 10 (10 ^ k / 3) = List.replicate k 3 :=
  ⟨Nat.Ioc_filter_dvd_card_eq_div (10 ^ k) 3, digits_ten_pow_div_three k⟩
