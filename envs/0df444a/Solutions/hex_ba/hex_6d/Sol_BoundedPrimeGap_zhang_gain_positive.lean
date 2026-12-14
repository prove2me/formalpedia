-- Prove2me | solution 1 for BoundedPrimeGap.zhang_gain_positive
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T07:42:20.325409+00:00
-- url     : https://prove2.me/submissions/db0cf01e-7cd0-4c2f-b6be-8edf50cd2a74

import Mathlib


lemma zhang_exp_neg_1200_lt : Real.exp (-1200 : ℝ) < 1 / (10:ℝ)^100 := by
  rw [Real.exp_neg, one_div]
  rw [inv_lt_inv₀ (Real.exp_pos 1200) (by positivity : (0:ℝ) < (10:ℝ)^100)]
  have h2 : (2:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    (10:ℝ)^100 < ((2:ℝ)^12)^100 := by gcongr <;> norm_num
    _ = (2:ℝ)^(12*100) := by rw [pow_mul]
    _ = (2:ℝ)^1200 := by norm_num
    _ < (Real.exp 1)^1200 := by gcongr
    _ = Real.exp 1200 := by rw [← Real.exp_nat_mul]; norm_num

lemma zhang_gain_margin :
    (722:ℝ)/181 * (3500000:ℝ)/3500361 * (1 - 1/(10:ℝ)^92) >
      (1168:ℝ)/293 * (1 + 1/(10:ℝ)^100) := by
  norm_num

/-- Zhang (Annals 179, 2014), §5.8: the coefficient omega is positive.
    Here written in the normalized form
        omega > 0  iff
        (2(2l+1)/(l+1)) * (k(1-kappa2)/(k+2l+1)) > 4(1+kappa1)/(1+4delta)
    with k = 3.5e6, l = 180, delta = 1/1168.  The hypotheses are the
    paper's explicit bounds (4.21) kappa1 < exp(-1200) and the relation
    kappa2 <= kappa1 * k(k+2l+1)(1+4delta)/((2l+1)(2l+2)) from §5. -/
theorem solution (κ1 κ2 : ℝ)
    (hκ1 : κ1 < Real.exp (-1200))
    (hκ2 : κ2 ≤ κ1 * ((3500000:ℝ) * 3500361 * (293/292) / (361*362))) :
    0 < (722:ℝ)/181 * (3500000:ℝ)/3500361 * (1 - κ2)
        - (1168:ℝ)/293 * (1 + κ1) := by
  have hκ1' : κ1 < 1 / (10:ℝ)^100 := lt_trans hκ1 zhang_exp_neg_1200_lt
  have hratio : ((3500000:ℝ) * 3500361 * (293/292) / (361*362)) < (10:ℝ)^8 := by
    norm_num
  have hκ2' : κ2 < 1 / (10:ℝ)^92 := by
    calc
      κ2 ≤ κ1 * ((3500000:ℝ) * 3500361 * (293/292) / (361*362)) := hκ2
      _ < (1 / (10:ℝ)^100) * ((3500000:ℝ) * 3500361 * (293/292) / (361*362)) := by
        gcongr
      _ < (1 / (10:ℝ)^100) * (10:ℝ)^8 := by gcongr
      _ = 1 / (10:ℝ)^92 := by norm_num [pow_add]
  have hm := zhang_gain_margin
  nlinarith

