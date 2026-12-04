-- Prove2me | solution 1 for RandModSubsetSum.eq_54
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:16:26.454134+00:00
-- url     : https://prove2.me/submissions/718e0c72-f292-4a87-9b7e-21cc04e0e9ee

import Mathlib
import Definitions.hex_b4.hex_d5.Def_RandModSubsetSum_RoundingLoss

namespace RMSAux

open RandModSubsetSum

lemma logb_lt_nat (x : ℝ) (k : ℕ) (hx : 0 < x) (h : x < 2 ^ k) : Real.logb 2 x < k := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx, Real.rpow_natCast]; exact h

lemma H_le (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (k : ℕ) (hk : 1 / t < 2 ^ k) :
    WildeQIT.binaryEntropy t ≤ (k + 2) * t := by
  unfold WildeQIT.binaryEntropy
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h1 : -(t * Real.logb 2 t) ≤ k * t := by
    have e : Real.logb 2 t = - Real.logb 2 (1 / t) := by
      rw [one_div, Real.logb_inv]; ring
    rw [e]
    have := logb_lt_nat (1 / t) k (by positivity) hk
    nlinarith
  have h2 : -((1 - t) * Real.logb 2 (1 - t)) ≤ 2 * t := by
    have h1t : 0 < 1 - t := by linarith
    have hlog : 1 - 1 / (1 - t) ≤ Real.log (1 - t) := by
      have := Real.one_sub_inv_le_log_of_pos h1t
      simpa [one_div] using this
    have hA : -((1 - t) * Real.log (1 - t)) ≤ t := by
      have hm := mul_le_mul_of_nonneg_left hlog h1t.le
      have e : (1 - t) * (1 - 1 / (1 - t)) = -t := by field_simp; ring
      linarith
    have hB : -((1 - t) * Real.logb 2 (1 - t)) = -((1 - t) * Real.log (1 - t)) / Real.log 2 := by
      rw [Real.logb]; ring
    rw [hB, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

lemma fq_eq (q : ℕ) (hq : 2 ≤ q) :
    fq q (1 / 10 ^ 17) = WildeQIT.binaryEntropy (1 / 10 ^ 17) + 1 / 10 ^ 17 * Real.logb 2 ((q : ℝ) - 1) := by
  unfold fq
  rw [if_neg (by omega), if_pos]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have : (1 : ℝ) / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
  have : (1 : ℝ) / 10 ^ 17 ≤ 1 / 2 := by norm_num
  linarith

end RMSAux

open RandModSubsetSum

theorem solution :
    fq 686 (1 / 10 ^ 17) + 124 * (fq 49 (1 / 10 ^ 17) + fq 7 (1 / 10 ^ 17)) < 1 / 10 ^ 12 := by
  have ht : (0 : ℝ) < 1 / 10 ^ 17 := by positivity
  have hH : WildeQIT.binaryEntropy (1 / 10 ^ 17) ≤ (57 + 2) * (1 / 10 ^ 17) := by
    have := RMSAux.H_le (1 / 10 ^ 17) ht (by norm_num) 57 (by norm_num)
    exact_mod_cast this
  rw [RMSAux.fq_eq 686 (by norm_num), RMSAux.fq_eq 49 (by norm_num), RMSAux.fq_eq 7 (by norm_num)]
  have l1 : Real.logb 2 ((686 : ℕ) - 1 : ℝ) < 10 := by
    have := RMSAux.logb_lt_nat 685 10 (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  have l2 : Real.logb 2 ((49 : ℕ) - 1 : ℝ) < 6 := by
    have := RMSAux.logb_lt_nat 48 6 (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  have l3 : Real.logb 2 ((7 : ℕ) - 1 : ℝ) < 3 := by
    have := RMSAux.logb_lt_nat 6 3 (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  have b1 := mul_le_mul_of_nonneg_left l1.le ht.le
  have b2 := mul_le_mul_of_nonneg_left l2.le ht.le
  have b3 := mul_le_mul_of_nonneg_left l3.le ht.le
  norm_num at hH b1 b2 b3 ⊢
  linarith
