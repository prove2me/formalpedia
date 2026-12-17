-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a228767
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:02.298487+00:00
-- url     : https://prove2.me/submissions/a0f11e0c-4614-456d-9f28-99ed16f6c07e

import Mathlib
import Definitions.hex_9b.hex_06.Def_Sublemma_Rem_oeis_a228767

set_option autoImplicit false

open Problem
open PowerSeries

-- Same argument as the merged proof by @25wrt2wrbr-max (sum_bernoulli, odd Bernoulli values).

open PowerSeries Problem

theorem transformed_succ (m : ℕ) :
    transformed (m + 1) =
      (-1 : ℚ) ^ (m + 1) * ((m + 1 : ℚ) + (Polynomial.bernoulli (m + 1)).eval 1
        + (m + 1 : ℚ) * 2 ^ m + (Polynomial.bernoulli (m + 1)).eval 2) / 2 := by
  have h x := congrArg (Polynomial.eval x) (Polynomial.sum_bernoulli m)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_monomial] at h
  unfold transformed input
  rw [Finset.sum_congr rfl fun k hk => show (-1 : ℚ) ^ (m + 1 - k) * ((m + 1).choose k : ℚ) *
      ((-1 : ℚ) ^ k * ((Polynomial.bernoulli k).eval 1 + (Polynomial.bernoulli k).eval 2) / 2) =
      (-1 : ℚ) ^ (m + 1) / 2 * (((m + 1).choose k : ℚ) * (Polynomial.bernoulli k).eval 1 +
        ((m + 1).choose k : ℚ) * (Polynomial.bernoulli k).eval 2) by
    rw [← Nat.sub_add_cancel (Finset.mem_range_succ_iff.mp hk), pow_add, Nat.add_sub_cancel]; ring,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1), h, h]
  simp
  ring

theorem term_two_add (k : ℕ) :
    term (k + 2) = (8 + 4 ^ (k + 2)) * (1 - 2 * ((k : ℚ) + 2)) / 8 := by
  have hodd : Odd (2 * k + 3) := ⟨k + 1, by ring⟩
  have hb1 : (Polynomial.bernoulli (2 * k + 3)).eval (1 : ℚ) = 0 := by
    rw [Polynomial.bernoulli_eval_one]; exact bernoulli'_eq_zero_of_odd hodd (by omega)
  have h := Polynomial.bernoulli_eval_one_add (2 * k + 3) (1 : ℚ)
  rw [show term (k + 2) = transformed (2 * k + 2 + 1) from rfl, transformed_succ]
  norm_num [hb1, hodd.neg_one_pow] at h ⊢
  rw [h, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring

theorem term_one : term 1 = -2 := by
  rw [show term 1 = transformed (0 + 1) from rfl, transformed_succ]
  norm_num [Polynomial.bernoulli_one]

theorem gf :
    (1 - X) ^ 2 * (1 - 4 * X) ^ 2 * mk term =
      (-X * (2 - 11 * X + 21 * X ^ 2 - 2 * X ^ 3 + 8 * X ^ 4) : PowerSeries ℚ) := by
  rw [show (1 - X) ^ 2 * (1 - 4 * X) ^ 2 * mk term = X ^ 0 * mk term - C 10 * (X ^ 1 * mk term)
      + C 33 * (X ^ 2 * mk term) - C 40 * (X ^ 3 * mk term) + C 16 * (X ^ 4 * mk term) by
      simp only [map_ofNat]; ring,
    show (-X * (2 - 11 * X + 21 * X ^ 2 - 2 * X ^ 3 + 8 * X ^ 4) : PowerSeries ℚ) =
      C 11 * X ^ 2 - C 2 * X ^ 1 - C 21 * X ^ 3 + C 2 * X ^ 4 - C 8 * X ^ 5 by
      simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
  rcases lt_or_ge n 6 with h | h
  · interval_cases n <;> norm_num [term_two_add, term_one, show term 0 = 0 from rfl]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [term_two_add]
    ring

theorem solution : term 1 = -2 ∧ (∀ k : ℕ,
    term (k+2) = (8 + 4^(k+2)) * (1 - 2*((k:ℚ)+2)) / 8) ∧
    (1-X)^2 * (1-4*X)^2 * mk term =
      (-X * (2 - 11*X + 21*X^2 - 2*X^3 + 8*X^4) : PowerSeries ℚ) := ⟨term_one, term_two_add, gf⟩
