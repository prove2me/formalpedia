-- Prove2me | solution 1 for LefebvreVariations.binomial_at_least_mean_le_six
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-29T01:11:45.666524+00:00
-- url     : https://prove2.me/submissions/c517a5ac-6788-48ab-871c-ac94379a07cc

import Mathlib
import Definitions.hex_71.hex_7d.Def_NeymanPearsonClassification_Basic

set_option autoImplicit false

open NeymanPearsonClassification

namespace BinW

lemma L1_1 (q : ℝ) (h0 : (0/1 : ℝ) < q) (h1 : q ≤ (1/2 : ℝ)) : q ≤ 1 * q^1 * (1-q)^0 := by
  have hs : 0 < q - (0/1 : ℝ) := by linarith
  have hw : q - (0/1 : ℝ) ≤ (1/2 : ℝ) - (0/1 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), pow_nonneg hs.le 1]

lemma L2_1 (q : ℝ) (h0 : (0/1 : ℝ) < q) (h1 : q ≤ (1/2 : ℝ)) : q ≤ 2 * q^1 * (1-q)^1 + 1 * q^2 * (1-q)^0 := by
  have hs : 0 < q - (0/1 : ℝ) := by linarith
  have hw : q - (0/1 : ℝ) ≤ (1/2 : ℝ) - (0/1 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 1) (sub_nonneg.mpr hw), pow_nonneg hs.le 1, pow_nonneg hs.le 2]

lemma L3_1 (q : ℝ) (h0 : (0/1 : ℝ) < q) (h1 : q ≤ (1/3 : ℝ)) : q ≤ 3 * q^1 * (1-q)^2 + 3 * q^2 * (1-q)^1 + 1 * q^3 * (1-q)^0 := by
  have hs : 0 < q - (0/1 : ℝ) := by linarith
  have hw : q - (0/1 : ℝ) ≤ (1/3 : ℝ) - (0/1 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 1) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 2) (sub_nonneg.mpr hw), pow_nonneg hs.le 1, pow_nonneg hs.le 2, pow_nonneg hs.le 3]

lemma L3_2 (q : ℝ) (h0 : (1/3 : ℝ) < q) (h1 : q ≤ (1/2 : ℝ)) : 1/4 ≤ 3 * q^2 * (1-q)^1 + 1 * q^3 * (1-q)^0 := by
  have hs : 0 < q - (1/3 : ℝ) := by linarith
  have hw : q - (1/3 : ℝ) ≤ (1/2 : ℝ) - (1/3 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 1) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 2) (sub_nonneg.mpr hw), pow_nonneg hs.le 1, pow_nonneg hs.le 2, pow_nonneg hs.le 3]

lemma L4_1 (q : ℝ) (h0 : (0/1 : ℝ) < q) (h1 : q ≤ (1/4 : ℝ)) : q ≤ 4 * q^1 * (1-q)^3 + 6 * q^2 * (1-q)^2 + 4 * q^3 * (1-q)^1 + 1 * q^4 * (1-q)^0 := by
  have hs : 0 < q - (0/1 : ℝ) := by linarith
  have hw : q - (0/1 : ℝ) ≤ (1/4 : ℝ) - (0/1 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 1) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 2) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hw), pow_nonneg hs.le 1, pow_nonneg hs.le 2, pow_nonneg hs.le 3, pow_nonneg hs.le 4]

lemma L4_2 (q : ℝ) (h0 : (1/4 : ℝ) < q) (h1 : q ≤ (1/2 : ℝ)) : 1/4 ≤ 6 * q^2 * (1-q)^2 + 4 * q^3 * (1-q)^1 + 1 * q^4 * (1-q)^0 := by
  have hs : 0 < q - (1/4 : ℝ) := by linarith
  have hw : q - (1/4 : ℝ) ≤ (1/2 : ℝ) - (1/4 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 1) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 2) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hw), pow_nonneg hs.le 1, pow_nonneg hs.le 2, pow_nonneg hs.le 3, pow_nonneg hs.le 4]

lemma L5_1 (q : ℝ) (h0 : (0/1 : ℝ) < q) (h1 : q ≤ (1/5 : ℝ)) : q ≤ 5 * q^1 * (1-q)^4 + 10 * q^2 * (1-q)^3 + 10 * q^3 * (1-q)^2 + 5 * q^4 * (1-q)^1 + 1 * q^5 * (1-q)^0 := by
  have hs : 0 < q - (0/1 : ℝ) := by linarith
  have hw : q - (0/1 : ℝ) ≤ (1/5 : ℝ) - (0/1 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 1) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 2) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 4) (sub_nonneg.mpr hw), pow_nonneg hs.le 1, pow_nonneg hs.le 2, pow_nonneg hs.le 3, pow_nonneg hs.le 4, pow_nonneg hs.le 5]

lemma L5_2 (q : ℝ) (h0 : (1/5 : ℝ) < q) (h1 : q ≤ (2/5 : ℝ)) : 1/4 ≤ 10 * q^2 * (1-q)^3 + 10 * q^3 * (1-q)^2 + 5 * q^4 * (1-q)^1 + 1 * q^5 * (1-q)^0 := by
  have hs : 0 < q - (1/5 : ℝ) := by linarith
  have hw : q - (1/5 : ℝ) ≤ (2/5 : ℝ) - (1/5 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 1) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 2) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 4) (sub_nonneg.mpr hw), pow_nonneg hs.le 1, pow_nonneg hs.le 2, pow_nonneg hs.le 3, pow_nonneg hs.le 4, pow_nonneg hs.le 5]

lemma L5_3 (q : ℝ) (h0 : (2/5 : ℝ) < q) (h1 : q ≤ (1/2 : ℝ)) : 1/4 ≤ 10 * q^3 * (1-q)^2 + 5 * q^4 * (1-q)^1 + 1 * q^5 * (1-q)^0 := by
  have hs : 0 < q - (2/5 : ℝ) := by linarith
  have hw : q - (2/5 : ℝ) ≤ (1/2 : ℝ) - (2/5 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 1) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 2) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 4) (sub_nonneg.mpr hw), pow_nonneg hs.le 1, pow_nonneg hs.le 2, pow_nonneg hs.le 3, pow_nonneg hs.le 4, pow_nonneg hs.le 5]

lemma L6_1 (q : ℝ) (h0 : (0/1 : ℝ) < q) (h1 : q ≤ (1/6 : ℝ)) : q ≤ 6 * q^1 * (1-q)^5 + 15 * q^2 * (1-q)^4 + 20 * q^3 * (1-q)^3 + 15 * q^4 * (1-q)^2 + 6 * q^5 * (1-q)^1 + 1 * q^6 * (1-q)^0 := by
  have hs : 0 < q - (0/1 : ℝ) := by linarith
  have hw : q - (0/1 : ℝ) ≤ (1/6 : ℝ) - (0/1 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 1) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 2) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 4) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 5) (sub_nonneg.mpr hw), pow_nonneg hs.le 1, pow_nonneg hs.le 2, pow_nonneg hs.le 3, pow_nonneg hs.le 4, pow_nonneg hs.le 5, pow_nonneg hs.le 6]

lemma L6_2 (q : ℝ) (h0 : (1/6 : ℝ) < q) (h1 : q ≤ (1/3 : ℝ)) : 1/4 ≤ 15 * q^2 * (1-q)^4 + 20 * q^3 * (1-q)^3 + 15 * q^4 * (1-q)^2 + 6 * q^5 * (1-q)^1 + 1 * q^6 * (1-q)^0 := by
  have hs : 0 < q - (1/6 : ℝ) := by linarith
  have hw : q - (1/6 : ℝ) ≤ (1/3 : ℝ) - (1/6 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 1) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 2) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 4) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 5) (sub_nonneg.mpr hw), pow_nonneg hs.le 1, pow_nonneg hs.le 2, pow_nonneg hs.le 3, pow_nonneg hs.le 4, pow_nonneg hs.le 5, pow_nonneg hs.le 6]

lemma L6_3 (q : ℝ) (h0 : (1/3 : ℝ) < q) (h1 : q ≤ (1/2 : ℝ)) : 1/4 ≤ 20 * q^3 * (1-q)^3 + 15 * q^4 * (1-q)^2 + 6 * q^5 * (1-q)^1 + 1 * q^6 * (1-q)^0 := by
  have hs : 0 < q - (1/3 : ℝ) := by linarith
  have hw : q - (1/3 : ℝ) ≤ (1/2 : ℝ) - (1/3 : ℝ) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hs.le 0) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 1) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 2) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 4) (sub_nonneg.mpr hw), mul_nonneg (pow_nonneg hs.le 5) (sub_nonneg.mpr hw), pow_nonneg hs.le 1, pow_nonneg hs.le 2, pow_nonneg hs.le 3, pow_nonneg hs.le 4, pow_nonneg hs.le 5, pow_nonneg hs.le 6]

end BinW

set_option maxHeartbeats 4000000 in
open BinW in
theorem solution (n : ℕ) (hn1 : 1 ≤ n) (hn6 : n ≤ 6) (q : ℝ)
    (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    min q (1 / 4) ≤ binomTail n q (n * q) := by
  have hm1 := min_le_left q (1/4)
  have hm2 := min_le_right q (1/4)
  interval_cases n
  · simp only [binomTail, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [show Nat.choose 1 0 = 1 from rfl, show Nat.choose 1 1 = 1 from rfl]
    (have := L1_1 q (by linarith) (by linarith); simp only [(show (q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inl (by linear_combination this))
  · simp only [binomTail, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [show Nat.choose 2 0 = 1 from rfl, show Nat.choose 2 1 = 2 from rfl, show Nat.choose 2 2 = 1 from rfl]
    (have := L2_1 q (by linarith) (by linarith); simp only [(show (2 * q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (2 * q ≤ 1) = True by exact eq_true (by linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inl (by linear_combination this))
  · simp only [binomTail, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [show Nat.choose 3 0 = 1 from rfl, show Nat.choose 3 1 = 3 from rfl, show Nat.choose 3 2 = 3 from rfl, show Nat.choose 3 3 = 1 from rfl]
    rcases le_or_gt q (1/3 : ℝ) with hk0 | hk0
    · (have := L3_1 q (by linarith) (by linarith); simp only [(show (3 * q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (3 * q ≤ 1) = True by exact eq_true (by linarith)), (show (3 * q ≤ 2) = True by exact eq_true (by linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inl (by linear_combination this))
    · (have := L3_2 q (by linarith) (by linarith); simp only [(show (3 * q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (3 * q ≤ 1) = False by exact eq_false (by intro h; linarith)), (show (3 * q ≤ 2) = True by exact eq_true (by linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inr (by linear_combination this))
  · simp only [binomTail, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [show Nat.choose 4 0 = 1 from rfl, show Nat.choose 4 1 = 4 from rfl, show Nat.choose 4 2 = 6 from rfl, show Nat.choose 4 3 = 4 from rfl, show Nat.choose 4 4 = 1 from rfl]
    rcases le_or_gt q (1/4 : ℝ) with hk0 | hk0
    · (have := L4_1 q (by linarith) (by linarith); simp only [(show (4 * q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (4 * q ≤ 1) = True by exact eq_true (by linarith)), (show (4 * q ≤ 2) = True by exact eq_true (by linarith)), (show (4 * q ≤ 3) = True by exact eq_true (by linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inl (by linear_combination this))
    · (have := L4_2 q (by linarith) (by linarith); simp only [(show (4 * q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (4 * q ≤ 1) = False by exact eq_false (by intro h; linarith)), (show (4 * q ≤ 2) = True by exact eq_true (by linarith)), (show (4 * q ≤ 3) = True by exact eq_true (by linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inr (by linear_combination this))
  · simp only [binomTail, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [show Nat.choose 5 0 = 1 from rfl, show Nat.choose 5 1 = 5 from rfl, show Nat.choose 5 2 = 10 from rfl, show Nat.choose 5 3 = 10 from rfl, show Nat.choose 5 4 = 5 from rfl, show Nat.choose 5 5 = 1 from rfl]
    rcases le_or_gt q (1/5 : ℝ) with hk0 | hk0
    · (have := L5_1 q (by linarith) (by linarith); simp only [(show (5 * q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (5 * q ≤ 1) = True by exact eq_true (by linarith)), (show (5 * q ≤ 2) = True by exact eq_true (by linarith)), (show (5 * q ≤ 3) = True by exact eq_true (by linarith)), (show (5 * q ≤ 4) = True by exact eq_true (by linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inl (by linear_combination this))
    · rcases le_or_gt q (2/5 : ℝ) with hk1 | hk1
      · (have := L5_2 q (by linarith) (by linarith); simp only [(show (5 * q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (5 * q ≤ 1) = False by exact eq_false (by intro h; linarith)), (show (5 * q ≤ 2) = True by exact eq_true (by linarith)), (show (5 * q ≤ 3) = True by exact eq_true (by linarith)), (show (5 * q ≤ 4) = True by exact eq_true (by linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inr (by linear_combination this))
      · (have := L5_3 q (by linarith) (by linarith); simp only [(show (5 * q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (5 * q ≤ 1) = False by exact eq_false (by intro h; linarith)), (show (5 * q ≤ 2) = False by exact eq_false (by intro h; linarith)), (show (5 * q ≤ 3) = True by exact eq_true (by linarith)), (show (5 * q ≤ 4) = True by exact eq_true (by linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inr (by linear_combination this))
  · simp only [binomTail, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [show Nat.choose 6 0 = 1 from rfl, show Nat.choose 6 1 = 6 from rfl, show Nat.choose 6 2 = 15 from rfl, show Nat.choose 6 3 = 20 from rfl, show Nat.choose 6 4 = 15 from rfl, show Nat.choose 6 5 = 6 from rfl, show Nat.choose 6 6 = 1 from rfl]
    rcases le_or_gt q (1/6 : ℝ) with hk0 | hk0
    · (have := L6_1 q (by linarith) (by linarith); simp only [(show (6 * q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (6 * q ≤ 1) = True by exact eq_true (by linarith)), (show (6 * q ≤ 2) = True by exact eq_true (by linarith)), (show (6 * q ≤ 3) = True by exact eq_true (by linarith)), (show (6 * q ≤ 4) = True by exact eq_true (by linarith)), (show (6 * q ≤ 5) = True by exact eq_true (by linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inl (by linear_combination this))
    · rcases le_or_gt q (1/3 : ℝ) with hk1 | hk1
      · (have := L6_2 q (by linarith) (by linarith); simp only [(show (6 * q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (6 * q ≤ 1) = False by exact eq_false (by intro h; linarith)), (show (6 * q ≤ 2) = True by exact eq_true (by linarith)), (show (6 * q ≤ 3) = True by exact eq_true (by linarith)), (show (6 * q ≤ 4) = True by exact eq_true (by linarith)), (show (6 * q ≤ 5) = True by exact eq_true (by linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inr (by linear_combination this))
      · (have := L6_3 q (by linarith) (by linarith); simp only [(show (6 * q ≤ 0) = False by exact eq_false (by intro h; linarith)), (show (6 * q ≤ 1) = False by exact eq_false (by intro h; linarith)), (show (6 * q ≤ 2) = False by exact eq_false (by intro h; linarith)), (show (6 * q ≤ 3) = True by exact eq_true (by linarith)), (show (6 * q ≤ 4) = True by exact eq_true (by linarith)), (show (6 * q ≤ 5) = True by exact eq_true (by linarith)), (show (q ≤ 1) = True by exact eq_true (by linarith)), if_true, if_false]; exact Or.inr (by linear_combination this))
