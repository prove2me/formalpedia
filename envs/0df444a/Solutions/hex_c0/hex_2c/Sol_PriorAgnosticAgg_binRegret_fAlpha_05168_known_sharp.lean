-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlpha_05168_known_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:40:45.913854+00:00
-- url     : https://prove2.me/submissions/2c4b6188-c401-45de-b270-bb30582c2ec5

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

lemma rpow_323_625_eq (r : ℝ) (hr : 0 < r) : (r ^ ((323:ℝ) / 625)) ^ (625:ℕ) = r ^ (323:ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num

lemma rpow_lb' (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) (h : c ^ 625 ≤ r ^ 323) : c ≤ r ^ ((323:ℝ) / 625) := by
  rw [← pow_le_pow_iff_left₀ hc (Real.rpow_nonneg hr.le _) (by norm_num : (625:ℕ) ≠ 0),
    rpow_323_625_eq r hr]; exact h

lemma rpow_ub' (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) (h : r ^ 323 ≤ c ^ 625) : r ^ ((323:ℝ) / 625) ≤ c := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hr.le _) hc (by norm_num : (625:ℕ) ≠ 0),
    rpow_323_625_eq r hr]; exact h

lemma rpow_lb_nat (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : c ^ 625 * b ^ 323 ≤ a ^ 323 * d ^ 625) :
    (c : ℝ) / d ≤ ((a : ℝ) / b) ^ ((323:ℝ) / 625) := by
  apply rpow_lb' _ _ (by positivity) (by positivity)
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

lemma rpow_ub_nat (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : a ^ 323 * d ^ 625 ≤ c ^ 625 * b ^ 323) :
    ((a : ℝ) / b) ^ ((323:ℝ) / 625) ≤ (c : ℝ) / d := by
  apply rpow_ub' _ _ (by positivity) (by positivity)
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem sharp35_main : 0.022598 ≤ binRegret (fAlpha 0.5168) 0 1 (813/1000) (9/1000) (2357/2500) 1 1 := by
  have hA0 : (422790715 / 10 ^ 10 : ℝ) ≤ (2805 / 1277494 : ℝ) ^ ((323:ℝ) / 625) := by
    have := rpow_lb_nat 2805 1277494 422790715 (10 ^ 10) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
    push_cast at this; norm_num at this ⊢; exact this
  have hC1 : (84235 / 21138 : ℝ) ^ ((323:ℝ) / 625) ≤ (20431560843 / 10 ^ 10 : ℝ) := by
    have := rpow_ub_nat 84235 21138 20431560843 (10 ^ 10) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
    push_cast at this; norm_num at this ⊢; exact this
  have hL0 : (4678998956 / 10 ^ 10 : ℝ) ≤ (187 / 813 : ℝ) ^ ((323:ℝ) / 625) := by
    have := rpow_lb_nat 187 813 4678998956 (10 ^ 10) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
    push_cast at this; norm_num at this ⊢; exact this
  have hL1 : (187 / 813 : ℝ) ^ ((323:ℝ) / 625) ≤ (4678998957 / 10 ^ 10 : ℝ) := by
    have := rpow_ub_nat 187 813 4678998957 (10 ^ 10) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
    push_cast at this; norm_num at this ⊢; exact this
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg, fAlpha]
  generalize (2805 / 1277494 : ℝ) ^ ((323:ℝ) / 625) = A at hA0 ⊢
  generalize hCdef : (84235 / 21138 : ℝ) ^ ((323:ℝ) / 625) = C at hC1 ⊢
  generalize (187 / 813 : ℝ) ^ ((323:ℝ) / 625) = L at hL0 hL1 ⊢
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) hA0
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hL0
  have hC : 0 < C := by
    rw [← hCdef]; positivity
  have t1 : (1 + A * L)⁻¹ ≤ (1 + (422790715 / 10 ^ 10) * (4678998956 / 10 ^ 10))⁻¹ := by gcongr
  have t1' : ((1 + (422790715 / 10 ^ 10 : ℝ) * (4678998956 / 10 ^ 10))⁻¹ - 1277494 / 1280299) ^ 2 ≤
      ((1 + A * L)⁻¹ - 1277494 / 1280299) ^ 2 := by
    have : (1 + (422790715 / 10 ^ 10 : ℝ) * (4678998956 / 10 ^ 10))⁻¹ - 1277494 / 1280299 ≤ 0 := by norm_num
    nlinarith
  have t2 : (1 + (20431560843 / 10 ^ 10) * (4678998957 / 10 ^ 10))⁻¹ ≤ (1 + C * L)⁻¹ := by gcongr
  have t2' : ((1 + (20431560843 / 10 ^ 10 : ℝ) * (4678998957 / 10 ^ 10))⁻¹ - 21138 / 105373) ^ 2 ≤
      ((1 + C * L)⁻¹ - 21138 / 105373) ^ 2 := by
    have : 0 ≤ (1 + (20431560843 / 10 ^ 10 : ℝ) * (4678998957 / 10 ^ 10))⁻¹ - 21138 / 105373 := by norm_num
    nlinarith
  have key : (11299 / 500000 : ℝ) ≤
      3840897 / 5000000 * ((1 + (422790715 / 10 ^ 10 : ℝ) * (4678998956 / 10 ^ 10))⁻¹ - 1277494 / 1280299) ^ 2
      + 1159103 / 5000000 * ((1 + (20431560843 / 10 ^ 10 : ℝ) * (4678998957 / 10 ^ 10))⁻¹ - 21138 / 105373) ^ 2 := by
    norm_num
  linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    0.022598 ≤ binRegret (fAlpha 0.5168) 0 1 (813/1000) (9/1000) (2357/2500) 1 1 :=
  sharp35_main

