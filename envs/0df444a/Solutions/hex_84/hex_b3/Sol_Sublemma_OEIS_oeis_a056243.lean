-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a056243
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:30:54.402669+00:00
-- url     : https://prove2.me/submissions/e87493ae-9537-4919-bffe-b8177ee55c8e

import Mathlib
import Definitions.hex_74.hex_e5.Def_Sublemma_Rem_oeis_a056243

set_option autoImplicit false

open Problem

/-!
Proof of Barker's closed form and generating function for A056243.

With m = n - 3, a(n) = Sum_{j <= m} (-1)^(m-j) C(m, j) C(m+2+2j, m+2). Reading C(N, m+2) as the
coefficient of X^(m+2) in (X+1)^N, the binomial theorem gives
Sum_j (-1)^(m-j) C(m, j) (X+1)^(m+2+2j) = (X+1)^(m+2) ((X+1)^2 - 1)^m = (X+1)^(m+2) (X+2)^m X^m,
so a(m+3) is the coefficient of X^2 in (X+1)^(m+2) (X+2)^m, which is
2^(m-3) (9 m^2 + 19 m + 8). The generating function follows by comparing coefficients.
-/

namespace OMA.Helpers

open Problem

section

open Polynomial

theorem a056243_poly (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), C ((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ)) * (X + 1) ^ (m + 2 + 2 * j) =
      (X + 1) ^ (m + 2) * (X + C 2) ^ m * X ^ m := by
  rw [mul_assoc, ← mul_pow, show (X + C 2) * X = (X + 1 : ℤ[X]) ^ 2 + (-1) by
    rw [show (C 2 : ℤ[X]) = 2 from rfl]; ring, add_pow ((X + 1 : ℤ[X]) ^ 2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, ← pow_mul]
  ring

theorem a056243_coeff (m : ℕ) :
    a (m + 3) = ((X + 1 : ℤ[X]) ^ (m + 2) * (X + C 2) ^ m).coeff 2 := by
  have h := congrArg (coeff · (2 + m)) (a056243_poly m)
  simp only [coeff_mul_X_pow, finsetSum_coeff, coeff_C_mul, coeff_X_add_one_pow] at h
  rw [← h]
  unfold a T
  rw [if_neg (by omega), show m + 3 - 2 = m + 1 by omega, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show m + 3 + 2 * j - 1 = m + 2 + 2 * j by omega,
    Nat.choose_symm_of_eq_add (show m + 2 + 2 * j = 2 * j + (2 + m) by omega)]

theorem a056243_closed8 (m : ℕ) : 8 * a (m + 3) = 2 ^ m * (9 * (m : ℤ) ^ 2 + 19 * m + 8) := by
  rw [a056243_coeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_X_add_one_pow,
    coeff_X_add_C_pow]
  rcases m with _ | _ | k
  · norm_num
  · norm_num
  · qify
    simp [Nat.cast_choose_two]
    ring

end

theorem a056243_closedQ (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 6) * (32 - 35 * (n : ℚ) + 9 * (n : ℚ) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := a056243_closed8 m
  have h' : (8 : ℚ) * (a (m + 3) : ℚ) = 2 ^ m * (9 * (m : ℚ) ^ 2 + 19 * m + 8) := by
    exact_mod_cast h
  have hz : (2 : ℚ) ^ (((m + 3 : ℕ) : ℤ) - 6) = 2 ^ m / 8 := by
    rw [show ((m + 3 : ℕ) : ℤ) - 6 = (m : ℤ) - 3 by push_cast; ring,
      zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    norm_num
  rw [hz]
  push_cast
  linear_combination (1 / 8 : ℚ) * h'

theorem a056243_small : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 9 ∧ a 5 = 41 := by
  decide

open PowerSeries in
theorem a056243_gf :
    PowerSeries.mk a * (1 - 2 * X) ^ 3 = X ^ 3 * (1 + 3 * X - X ^ 2) := by
  have hl : (PowerSeries.mk a) * (1 - 2 * X) ^ 3 =
      mk a - C 6 * (mk a * X ^ 1) + C 12 * (mk a * X ^ 2) - C 8 * (mk a * X ^ 3) := by
    simp only [map_ofNat]
    ring
  have hr : (X : ℤ⟦X⟧) ^ 3 * (1 + 3 * X - X ^ 2) = X ^ 3 + C 3 * X ^ 4 - X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [hl, hr]
  ext k
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases lt_or_ge k 6 with h | h
  · interval_cases k <;> simp [a056243_small]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
  have c3 : 8 * a (j + 6) = _ := a056243_closed8 (j + 3)
  have c2 : 8 * a (j + 5) = _ := a056243_closed8 (j + 2)
  have c1 : 8 * a (j + 4) = _ := a056243_closed8 (j + 1)
  have c0 := a056243_closed8 j
  push_cast at c3 c2 c1 c0
  have : 8 * (a (j + 6) - 6 * a (j + 5) + 12 * a (j + 4) - 8 * a (j + 3)) = 0 := by
    linear_combination c3 - 6 * c2 + 12 * c1 - 8 * c0
  simp
  omega

end OMA.Helpers

open PowerSeries in
theorem solution :
    (∀ n : ℕ, 3 ≤ n →
      (a n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 6) * (32 - 35 * (n : ℚ) + 9 * (n : ℚ) ^ 2)) ∧
    PowerSeries.mk a * (1 - 2 * X) ^ 3 = X ^ 3 * (1 + 3 * X - X ^ 2) :=
  ⟨OMA.Helpers.a056243_closedQ, OMA.Helpers.a056243_gf⟩
