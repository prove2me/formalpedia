-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a308815
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:38.794868+00:00
-- url     : https://prove2.me/submissions/1ef01129-f77a-4809-99a7-6797f86c3bb3

import Mathlib
import Definitions.hex_c4.hex_dc.Def_Sublemma_Rem_oeis_a308815

set_option autoImplicit false

open Problem

namespace Problem
open Finset

def H (n j : ℕ) : ℚ := n.choose j * (-1 / 2 : ℚ) ^ j * catalan (n + j)

def c (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), H n j

def G (n j : ℕ) : ℚ := 2 * j * (6*j^2*n^2 + 13*j^2*n + 5*j^2 + 48*j*n^3 + 185*j*n^2 + 225*j*n + 82*j + 42*n^4 + 226*n^3 + 430*n^2 + 340*n + 96 : ℚ) / ((n + 2) * (n + j + 2)) * (n + 2).choose j * (-1 / 2 : ℚ) ^ j * catalan (n + j)

lemma u (N j : ℕ) : (N.choose j : ℚ) = (N + 1).choose j * (N + 1 - j) / (N + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases le_or_gt j (N + 1) with h | h
  · have := Nat.choose_mul_succ_eq N j
    qify [h] at this
    exact this
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : N < j)]

lemma v (N r : ℕ) : (N.choose (r + 1) : ℚ) = N.choose r * (N - r) / (r + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases le_or_gt r N with h | h
  · have := Nat.choose_succ_right_eq N r
    qify [h] at this
    exact this
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : N < r + 1)]

lemma catS (m : ℕ) : (catalan (m + 1) : ℚ) = 2 * (2 * m + 1) / (m + 2) * catalan m := by
  have := congrArg (Nat.cast (R := ℚ)) (Nat.succ_mul_centralBinom_succ m)
  simp only [catalan_eq_centralBinom_div, Nat.cast_div_charZero (Nat.succ_dvd_centralBinom _)]
  push_cast at *
  field_simp
  linear_combination (m + 2) * this

lemma tel (n j : ℕ) :
    (2 * (n : ℚ) + 1) * (2 * n + 2) * (3 * n + 5) * H n j
      - (n + 1) * (21 * n ^ 2 + 53 * n + 31) * H (n + 1) j
      - (n + 2) * (2 * n + 5) * (3 * n + 2) * H (n + 2) j
      = G n (j + 1) - G n j := by
  unfold H G
  rw [show n + 1 + j = n + j + 1 by ring, show n + 2 + j = n + j + 1 + 1 by ring,
    show n + (j + 1) = n + j + 1 by ring, catS (n + j + 1), catS, u n, u (n + 1), v, pow_succ]
  push_cast
  field_simp
  ring

lemma ext (m k : ℕ) (h : m < k) : ∑ j ∈ range k, H m j = c m :=
  (sum_subset (range_subset_range.2 h) fun j _ hj => by
    simp at hj; simp [H, Nat.choose_eq_zero_of_lt (by omega : m < j)]).symm

lemma L2 (n : ℕ) :
    (2 * (n : ℚ) + 1) * (2 * n + 2) * (3 * n + 5) * c n
      - (n + 1) * (21 * n ^ 2 + 53 * n + 31) * c (n + 1)
      - (n + 2) * (2 * n + 5) * (3 * n + 2) * c (n + 2) = 0 := by
  rw [← ext n (n + 3) (by omega), ← ext (n + 1) (n + 3) (by omega), ← ext (n + 2) (n + 3) (by omega),
    mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_congr rfl fun j _ => tel n j,
    sum_range_sub]
  simp [G]

lemma refl (n : ℕ) : (a n : ℚ) = (-32) ^ n * c n := by
  unfold a c H
  push_cast
  rw [← sum_range_reflect, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hj)
  rw [show j + k + 1 - 1 - j = k by omega, show 2 * (j + k) - k = j + k + j by omega,
    ← Nat.choose_symm_add, show (-32 : ℚ) = 16 * (-2) by norm_num, mul_pow, pow_add (-2 : ℚ)]
  have : (-2 : ℚ) ^ j * (-1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination -16 ^ (j + k) * (-2) ^ k * ((j + k).choose j : ℚ) * catalan (j + k + j) * this

end Problem

open Problem in
theorem solution :
    ∀ n : ℕ, 3 ≤ n →
      (n : ℤ) * (2 * n + 1) * a n - 32 * (9 * (n : ℤ) - 4) * (n - 1) * a (n - 1)
        + 1024 * (3 * (n : ℤ) ^ 2 - 23 * n + 29) * a (n - 2)
        + 65536 * ((n : ℤ) - 2) * (2 * n - 5) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← Int.cast_inj (α := ℚ)]
  simp only [Nat.reduceSubDiff]
  push_cast [refl]
  have := L2 m
  have := L2 (m + 1)
  push_cast at *
  apply mul_left_cancel₀ (by positivity : (3 * (m : ℚ) + 5) ≠ 0)
  simp only [pow_succ]
  linear_combination 32768 * (-32 : ℚ) ^ m * (L2 m + this)
