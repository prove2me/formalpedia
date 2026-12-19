-- Prove2me | solution 1 for ChoresWMMS.alpha_lower_piece_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:44:27.177987+00:00
-- url     : https://prove2.me/submissions/1415efcf-4a06-4a48-8b07-86c37ae4bb6f

import Mathlib

open Real

namespace L41

/-- The analysis parameter `α(ρ,r)` of Nguyen–Elbassioni–Rothe, eq. (3). -/
noncomputable def α (ρ r : ℝ) : ℝ := ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)

theorem den_pos {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) : 0 < (1 + Real.log ρ) / ρ - 1 / r := by
  have hρ0 : 0 < ρ := by linarith
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have h1 : 1 / r < 1 / ρ := one_div_lt_one_div_of_lt hρ0 hρr
  have h2 : 1 / ρ < (1 + Real.log ρ) / ρ := div_lt_div_of_pos_right (by linarith) hρ0
  linarith

theorem core {ρ r m : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (hm : 0 < m)
    (h : m * ((1 + Real.log ρ) / ρ) ≤ 2 + Real.log m - Real.log ρ) : ρ + m ≤ α ρ r := by
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by linarith
  have hA := den_pos hρ hρr
  unfold α
  have hlog : Real.log (r / ρ) = (Real.log m - Real.log ρ) + Real.log (r / m) := by
    rw [Real.log_div (ne_of_gt hr0) (ne_of_gt hρ0), Real.log_div (ne_of_gt hr0) (ne_of_gt hm)]; ring
  have hrm : 1 - m / r ≤ Real.log (r / m) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hr0 hm)
    rwa [inv_div] at this
  have key : m * ((1 + Real.log ρ) / ρ - 1 / r) ≤ 1 + Real.log (r / ρ) := by
    rw [hlog]
    have : m * (1 / r) = m / r := by ring
    nlinarith
  have : m ≤ (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by
    rw [le_div_iff₀ hA]; linarith
  linarith

theorem ival {ρ r : ℝ} (a b m gb gm Ugb Lgm : ℝ) (hρ : 1 < ρ) (hρr : ρ < r) (ha : 1 ≤ a)
    (hρa : a ≤ ρ) (hρb : ρ ≤ b) (hm : 0 < m) (hgb : 0 < gb) (hgm : 0 < gm)
    (hma : (20621/5000 : ℝ) - a ≤ m) (hUgb : Real.log gb ≤ Ugb) (hLgm : Lgm ≤ Real.log gm)
    (hU0 : 0 ≤ Ugb + b / gb - 1)
    (hchk : m * (1 + (Ugb + b / gb - 1)) / a ≤ 2 + (Lgm + 1 - gm / m) - (Ugb + b / gb - 1)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  have hρ0 : 0 < ρ := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlogρ : Real.log ρ ≤ Ugb + b / gb - 1 := by
    have h1 : Real.log ρ ≤ Real.log b := Real.log_le_log hρ0 hρb
    have h2 : Real.log (b / gb) ≤ b / gb - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 hgb)
    rw [Real.log_div (ne_of_gt hb0) (ne_of_gt hgb)] at h2
    linarith
  have hlogm : Lgm + 1 - gm / m ≤ Real.log m := by
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hm hgm)
    rw [inv_div, Real.log_div (ne_of_gt hm) (ne_of_gt hgm)] at h2
    linarith
  have hl0 : 0 ≤ Real.log ρ := Real.log_nonneg (le_of_lt hρ)
  have hfrac : (1 + Real.log ρ) / ρ ≤ (1 + (Ugb + b / gb - 1)) / a := by
    apply div_le_div₀ (by linarith) (by linarith) ha0 hρa
  have h : m * ((1 + Real.log ρ) / ρ) ≤ 2 + Real.log m - Real.log ρ := by
    have := mul_le_mul_of_nonneg_left hfrac (le_of_lt hm)
    have e : m * ((1 + (Ugb + b / gb - 1)) / a) = m * (1 + (Ugb + b / gb - 1)) / a := by ring
    linarith
  have := core hρ hρr hm h
  linarith


theorem lg0 : (949550029/10000000000 : ℝ) ≤ Real.log (563/512 : ℝ) ∧ Real.log (563/512 : ℝ) ≤ (59346877/625000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (51/563 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (51/563 : ℝ)) = - Real.log (563/512 : ℝ) := by
    rw [show (1 : ℝ) - (51/563 : ℝ) = ((563/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg1 : (479213541/5000000000 : ℝ) ≤ Real.log (1127/1024 : ℝ) ∧ Real.log (1127/1024 : ℝ) ≤ (191685417/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (103/1127 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (103/1127 : ℝ)) = - Real.log (1127/1024 : ℝ) := by
    rw [show (1 : ℝ) - (103/1127 : ℝ) = ((1127/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg2 : (967296263/10000000000 : ℝ) ≤ Real.log (141/128 : ℝ) ∧ Real.log (141/128 : ℝ) ≤ (483648133/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (13/141 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (13/141 : ℝ)) = - Real.log (141/128 : ℝ) := by
    rw [show (1 : ℝ) - (13/141 : ℝ) = ((141/128 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg3 : (976157583/10000000000 : ℝ) ≤ Real.log (1129/1024 : ℝ) ∧ Real.log (1129/1024 : ℝ) ≤ (488078793/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (105/1129 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (105/1129 : ℝ)) = - Real.log (1129/1024 : ℝ) := by
    rw [show (1 : ℝ) - (105/1129 : ℝ) = ((1129/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg4 : (985011059/10000000000 : ℝ) ≤ Real.log (565/512 : ℝ) ∧ Real.log (565/512 : ℝ) ≤ (492505531/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (53/565 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (53/565 : ℝ)) = - Real.log (565/512 : ℝ) := by
    rw [show (1 : ℝ) - (53/565 : ℝ) = ((565/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg5 : (993856703/10000000000 : ℝ) ≤ Real.log (1131/1024 : ℝ) ∧ Real.log (1131/1024 : ℝ) ≤ (496928353/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (107/1131 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (107/1131 : ℝ)) = - Real.log (1131/1024 : ℝ) := by
    rw [show (1 : ℝ) - (107/1131 : ℝ) = ((1131/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg6 : (1002694529/10000000000 : ℝ) ≤ Real.log (283/256 : ℝ) ∧ Real.log (283/256 : ℝ) ≤ (1002694533/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (27/283 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (27/283 : ℝ)) = - Real.log (283/256 : ℝ) := by
    rw [show (1 : ℝ) - (27/283 : ℝ) = ((283/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg7 : (2210203207/2000000000 : ℝ) ≤ Real.log (773/256 : ℝ) ∧ Real.log (773/256 : ℝ) ≤ (5525508023/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (261/773 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (261/773 : ℝ)) = - Real.log (773/512 : ℝ) := by
    rw [show (1 : ℝ) - (261/773 : ℝ) = ((773/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (773/256 : ℝ) = 1 * Real.log 2 + Real.log (773/512 : ℝ) := by
    rw [show (773/256 : ℝ) = (2:ℝ) ^ 1 * (773/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg8 : (11057482249/10000000000 : ℝ) ≤ Real.log (1547/512 : ℝ) ∧ Real.log (1547/512 : ℝ) ≤ (552874113/500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (523/1547 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (523/1547 : ℝ)) = - Real.log (1547/1024 : ℝ) := by
    rw [show (1 : ℝ) - (523/1547 : ℝ) = ((1547/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1547/512 : ℝ) = 1 * Real.log 2 + Real.log (1547/1024 : ℝ) := by
    rw [show (1547/512 : ℝ) = (2:ℝ) ^ 1 * (1547/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg9 : (2212788857/2000000000 : ℝ) ≤ Real.log (387/128 : ℝ) ∧ Real.log (387/128 : ℝ) ≤ (1382993037/1250000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (131/387 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (131/387 : ℝ)) = - Real.log (387/256 : ℝ) := by
    rw [show (1 : ℝ) - (131/387 : ℝ) = ((387/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (387/128 : ℝ) = 1 * Real.log 2 + Real.log (387/256 : ℝ) := by
    rw [show (387/128 : ℝ) = (2:ℝ) ^ 1 * (387/256 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg10 : (11070402149/10000000000 : ℝ) ≤ Real.log (1549/512 : ℝ) ∧ Real.log (1549/512 : ℝ) ≤ (11070402157/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (525/1549 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (525/1549 : ℝ)) = - Real.log (1549/1024 : ℝ) := by
    rw [show (1 : ℝ) - (525/1549 : ℝ) = ((1549/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1549/512 : ℝ) = 1 * Real.log 2 + Real.log (1549/1024 : ℝ) := by
    rw [show (1549/512 : ℝ) = (2:ℝ) ^ 1 * (1549/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem cov938 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897666143/2621440000 : ℝ) ≤ ρ) (hb : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r :=
  ival (2897666143/2621440000 : ℝ) (724420441/655360000 : ℝ) (1582735341/524288000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)

theorem cov937 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448825261/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897666143/2621440000 : ℝ) with hb | hb
  · exact ival (1448825261/1310720000 : ℝ) (2897666143/2621440000 : ℝ) (3956846163/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov938 hρ hρr (by linarith) hc

theorem cov936 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897634901/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448825261/1310720000 : ℝ) with hb | hb
  · exact ival (2897634901/2621440000 : ℝ) (1448825261/1310720000 : ℝ) (7913707947/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov937 hρ hρr (by linarith) hc

theorem cov935 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36220241/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897634901/2621440000 : ℝ) with hb | hb
  · exact ival (36220241/32768000 : ℝ) (2897634901/2621440000 : ℝ) (494607723/163840000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov936 hρ hρr (by linarith) hc

theorem cov934 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897603659/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36220241/32768000 : ℝ) with hb | hb
  · exact ival (2897603659/2621440000 : ℝ) (36220241/32768000 : ℝ) (7913739189/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov935 hρ hρr (by linarith) hc

theorem cov933 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448794019/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897603659/2621440000 : ℝ) with hb | hb
  · exact ival (1448794019/1310720000 : ℝ) (2897603659/2621440000 : ℝ) (791375481/262144000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov934 hρ hρr (by linarith) hc

theorem cov932 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897572417/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448794019/1310720000 : ℝ) with hb | hb
  · exact ival (2897572417/2621440000 : ℝ) (1448794019/1310720000 : ℝ) (7913770431/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov933 hρ hρr (by linarith) hc

theorem cov931 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724389199/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897572417/2621440000 : ℝ) with hb | hb
  · exact ival (724389199/655360000 : ℝ) (2897572417/2621440000 : ℝ) (1978446513/655360000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov932 hρ hρr (by linarith) hc

theorem cov930 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115901647/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724389199/655360000 : ℝ) with hb | hb
  · exact ival (115901647/104857600 : ℝ) (724389199/655360000 : ℝ) (7913801673/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov931 hρ hρr (by linarith) hc

theorem cov929 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448762777/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115901647/104857600 : ℝ) with hb | hb
  · exact ival (1448762777/1310720000 : ℝ) (115901647/104857600 : ℝ) (3956908647/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov930 hρ hρr (by linarith) hc

theorem cov928 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897509933/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448762777/1310720000 : ℝ) with hb | hb
  · exact ival (2897509933/2621440000 : ℝ) (1448762777/1310720000 : ℝ) (1582766583/524288000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov929 hρ hρr (by linarith) hc

theorem cov927 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362186789/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897509933/2621440000 : ℝ) with hb | hb
  · exact ival (362186789/327680000 : ℝ) (2897509933/2621440000 : ℝ) (989231067/327680000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov928 hρ hρr (by linarith) hc

theorem cov926 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897478691/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362186789/327680000 : ℝ) with hb | hb
  · exact ival (2897478691/2621440000 : ℝ) (362186789/327680000 : ℝ) (7913864157/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov927 hρ hρr (by linarith) hc

theorem cov925 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289746307/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897478691/2621440000 : ℝ) with hb | hb
  · exact ival (289746307/262144000 : ℝ) (2897478691/2621440000 : ℝ) (3956939889/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov926 hρ hρr (by linarith) hc

theorem cov924 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897447449/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289746307/262144000 : ℝ) with hb | hb
  · exact ival (2897447449/2621440000 : ℝ) (289746307/262144000 : ℝ) (7913895399/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov925 hρ hρr (by linarith) hc

theorem cov923 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724357957/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897447449/2621440000 : ℝ) with hb | hb
  · exact ival (724357957/655360000 : ℝ) (2897447449/2621440000 : ℝ) (395695551/131072000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov924 hρ hρr (by linarith) hc

theorem cov922 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897416207/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724357957/655360000 : ℝ) with hb | hb
  · exact ival (2897416207/2621440000 : ℝ) (724357957/655360000 : ℝ) (7913926641/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov923 hρ hρr (by linarith) hc

theorem cov921 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448700293/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897416207/2621440000 : ℝ) with hb | hb
  · exact ival (1448700293/1310720000 : ℝ) (2897416207/2621440000 : ℝ) (3956971131/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov922 hρ hρr (by linarith) hc

theorem cov920 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579476993/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448700293/1310720000 : ℝ) with hb | hb
  · exact ival (579476993/524288000 : ℝ) (1448700293/1310720000 : ℝ) (7913957883/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov921 hρ hρr (by linarith) hc

theorem cov919 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11317849/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579476993/524288000 : ℝ) with hb | hb
  · exact ival (11317849/10240000 : ℝ) (579476993/524288000 : ℝ) (30913959/10240000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov920 hρ hρr (by linarith) hc

theorem cov918 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897353723/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11317849/10240000 : ℝ) with hb | hb
  · exact ival (2897353723/2621440000 : ℝ) (11317849/10240000 : ℝ) (63311913/20971520 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov919 hρ hρr (by linarith) hc

theorem cov917 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448669051/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897353723/2621440000 : ℝ) with hb | hb
  · exact ival (1448669051/1310720000 : ℝ) (2897353723/2621440000 : ℝ) (3957002373/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov918 hρ hρr (by linarith) hc

theorem cov916 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897322481/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448669051/1310720000 : ℝ) with hb | hb
  · exact ival (2897322481/2621440000 : ℝ) (1448669051/1310720000 : ℝ) (7914020367/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov917 hρ hρr (by linarith) hc

theorem cov915 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144865343/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897322481/2621440000 : ℝ) with hb | hb
  · exact ival (144865343/131072000 : ℝ) (2897322481/2621440000 : ℝ) (1978508997/655360000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov916 hρ hρr (by linarith) hc

theorem cov914 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897291239/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144865343/131072000 : ℝ) with hb | hb
  · exact ival (2897291239/2621440000 : ℝ) (144865343/131072000 : ℝ) (7914051609/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov915 hρ hρr (by linarith) hc

theorem cov913 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448637809/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897291239/2621440000 : ℝ) with hb | hb
  · exact ival (1448637809/1310720000 : ℝ) (2897291239/2621440000 : ℝ) (791406723/262144000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov914 hρ hρr (by linarith) hc

theorem cov912 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897259997/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448637809/1310720000 : ℝ) with hb | hb
  · exact ival (2897259997/2621440000 : ℝ) (1448637809/1310720000 : ℝ) (7914082851/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov913 hρ hρr (by linarith) hc

theorem cov911 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362155547/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897259997/2621440000 : ℝ) with hb | hb
  · exact ival (362155547/327680000 : ℝ) (2897259997/2621440000 : ℝ) (989262309/327680000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov912 hρ hρr (by linarith) hc

theorem cov910 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579445751/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362155547/327680000 : ℝ) with hb | hb
  · exact ival (579445751/524288000 : ℝ) (362155547/327680000 : ℝ) (7914114093/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov911 hρ hρr (by linarith) hc

theorem cov909 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448606567/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579445751/524288000 : ℝ) with hb | hb
  · exact ival (1448606567/1310720000 : ℝ) (579445751/524288000 : ℝ) (3957064857/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov910 hρ hρr (by linarith) hc

theorem cov908 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897197513/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448606567/1310720000 : ℝ) with hb | hb
  · exact ival (2897197513/2621440000 : ℝ) (1448606567/1310720000 : ℝ) (1582829067/524288000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov909 hρ hρr (by linarith) hc

theorem cov907 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724295473/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897197513/2621440000 : ℝ) with hb | hb
  · exact ival (724295473/655360000 : ℝ) (2897197513/2621440000 : ℝ) (1978540239/655360000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov908 hρ hρr (by linarith) hc

theorem cov906 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897166271/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724295473/655360000 : ℝ) with hb | hb
  · exact ival (2897166271/2621440000 : ℝ) (724295473/655360000 : ℝ) (7914176577/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov907 hρ hρr (by linarith) hc

theorem cov905 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57943013/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897166271/2621440000 : ℝ) with hb | hb
  · exact ival (57943013/52428800 : ℝ) (2897166271/2621440000 : ℝ) (3957096099/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov906 hρ hρr (by linarith) hc

theorem cov904 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897135029/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57943013/52428800 : ℝ) with hb | hb
  · exact ival (2897135029/2621440000 : ℝ) (57943013/52428800 : ℝ) (7914207819/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov905 hρ hρr (by linarith) hc

theorem cov903 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181069963/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897135029/2621440000 : ℝ) with hb | hb
  · exact ival (181069963/163840000 : ℝ) (2897135029/2621440000 : ℝ) (98927793/32768000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov904 hρ hρr (by linarith) hc

theorem cov902 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897103787/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181069963/163840000 : ℝ) with hb | hb
  · exact ival (2897103787/2621440000 : ℝ) (181069963/163840000 : ℝ) (7914239061/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov903 hρ hρr (by linarith) hc

theorem cov901 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448544083/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897103787/2621440000 : ℝ) with hb | hb
  · exact ival (1448544083/1310720000 : ℝ) (2897103787/2621440000 : ℝ) (3957127341/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov902 hρ hρr (by linarith) hc

theorem cov900 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579414509/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448544083/1310720000 : ℝ) with hb | hb
  · exact ival (579414509/524288000 : ℝ) (1448544083/1310720000 : ℝ) (7914270303/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov901 hρ hρr (by linarith) hc

theorem cov899 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724264231/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579414509/524288000 : ℝ) with hb | hb
  · exact ival (724264231/655360000 : ℝ) (579414509/524288000 : ℝ) (1978571481/655360000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov900 hρ hρr (by linarith) hc

theorem cov898 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897041303/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724264231/655360000 : ℝ) with hb | hb
  · exact ival (2897041303/2621440000 : ℝ) (724264231/655360000 : ℝ) (1582860309/524288000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov899 hρ hρr (by linarith) hc

theorem cov897 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448512841/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897041303/2621440000 : ℝ) with hb | hb
  · exact ival (1448512841/1310720000 : ℝ) (2897041303/2621440000 : ℝ) (3957158583/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov898 hρ hρr (by linarith) hc

theorem cov896 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897010061/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448512841/1310720000 : ℝ) with hb | hb
  · exact ival (2897010061/2621440000 : ℝ) (1448512841/1310720000 : ℝ) (7914332787/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov897 hρ hρr (by linarith) hc

theorem cov895 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72424861/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897010061/2621440000 : ℝ) with hb | hb
  · exact ival (72424861/65536000 : ℝ) (2897010061/2621440000 : ℝ) (989293551/327680000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov896 hρ hρr (by linarith) hc

theorem cov894 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896978819/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72424861/65536000 : ℝ) with hb | hb
  · exact ival (2896978819/2621440000 : ℝ) (72424861/65536000 : ℝ) (7914364029/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov895 hρ hρr (by linarith) hc

theorem cov893 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448481599/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896978819/2621440000 : ℝ) with hb | hb
  · exact ival (1448481599/1310720000 : ℝ) (2896978819/2621440000 : ℝ) (158287593/52428800 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov894 hρ hρr (by linarith) hc

theorem cov892 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896947577/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448481599/1310720000 : ℝ) with hb | hb
  · exact ival (2896947577/2621440000 : ℝ) (1448481599/1310720000 : ℝ) (7914395271/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov893 hρ hρr (by linarith) hc

theorem cov891 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724232989/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896947577/2621440000 : ℝ) with hb | hb
  · exact ival (724232989/655360000 : ℝ) (2896947577/2621440000 : ℝ) (1978602723/655360000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov892 hρ hρr (by linarith) hc

theorem cov890 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579383267/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724232989/655360000 : ℝ) with hb | hb
  · exact ival (579383267/524288000 : ℝ) (724232989/655360000 : ℝ) (7914426513/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov891 hρ hρr (by linarith) hc

theorem cov889 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448450357/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579383267/524288000 : ℝ) with hb | hb
  · exact ival (1448450357/1310720000 : ℝ) (579383267/524288000 : ℝ) (3957221067/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov890 hρ hρr (by linarith) hc

theorem cov888 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896885093/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448450357/1310720000 : ℝ) with hb | hb
  · exact ival (2896885093/2621440000 : ℝ) (1448450357/1310720000 : ℝ) (1582891551/524288000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov889 hρ hρr (by linarith) hc

theorem cov887 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90527171/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896885093/2621440000 : ℝ) with hb | hb
  · exact ival (90527171/81920000 : ℝ) (2896885093/2621440000 : ℝ) (247327293/81920000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov888 hρ hρr (by linarith) hc

theorem cov886 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896853851/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90527171/81920000 : ℝ) with hb | hb
  · exact ival (2896853851/2621440000 : ℝ) (90527171/81920000 : ℝ) (7914488997/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov887 hρ hρr (by linarith) hc

theorem cov885 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289683823/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896853851/2621440000 : ℝ) with hb | hb
  · exact ival (289683823/262144000 : ℝ) (2896853851/2621440000 : ℝ) (3957252309/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov886 hρ hρr (by linarith) hc

theorem cov884 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896822609/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289683823/262144000 : ℝ) with hb | hb
  · exact ival (2896822609/2621440000 : ℝ) (289683823/262144000 : ℝ) (7914520239/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov885 hρ hρr (by linarith) hc

theorem cov883 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724201747/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896822609/2621440000 : ℝ) with hb | hb
  · exact ival (724201747/655360000 : ℝ) (2896822609/2621440000 : ℝ) (395726793/131072000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov884 hρ hρr (by linarith) hc

theorem cov882 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896791367/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724201747/655360000 : ℝ) with hb | hb
  · exact ival (2896791367/2621440000 : ℝ) (724201747/655360000 : ℝ) (7914551481/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov883 hρ hρr (by linarith) hc

theorem cov881 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448387873/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896791367/2621440000 : ℝ) with hb | hb
  · exact ival (1448387873/1310720000 : ℝ) (2896791367/2621440000 : ℝ) (3957283551/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov882 hρ hρr (by linarith) hc

theorem cov880 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23174081/20971520 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448387873/1310720000 : ℝ) with hb | hb
  · exact ival (23174081/20971520 : ℝ) (1448387873/1310720000 : ℝ) (7914582723/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov881 hρ hρr (by linarith) hc

theorem cov879 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362093063/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23174081/20971520 : ℝ) with hb | hb
  · exact ival (362093063/327680000 : ℝ) (23174081/20971520 : ℝ) (989324793/327680000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov880 hρ hρr (by linarith) hc

theorem cov878 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896728883/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362093063/327680000 : ℝ) with hb | hb
  · exact ival (2896728883/2621440000 : ℝ) (362093063/327680000 : ℝ) (1582922793/524288000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov879 hρ hρr (by linarith) hc

theorem cov877 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448356631/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896728883/2621440000 : ℝ) with hb | hb
  · exact ival (1448356631/1310720000 : ℝ) (2896728883/2621440000 : ℝ) (3957314793/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov878 hρ hρr (by linarith) hc

theorem cov876 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896697641/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448356631/1310720000 : ℝ) with hb | hb
  · exact ival (2896697641/2621440000 : ℝ) (1448356631/1310720000 : ℝ) (7914645207/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov877 hρ hρr (by linarith) hc

theorem cov875 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144834101/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896697641/2621440000 : ℝ) with hb | hb
  · exact ival (144834101/131072000 : ℝ) (2896697641/2621440000 : ℝ) (1978665207/655360000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov876 hρ hρr (by linarith) hc

theorem cov874 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896666399/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144834101/131072000 : ℝ) with hb | hb
  · exact ival (2896666399/2621440000 : ℝ) (144834101/131072000 : ℝ) (7914676449/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov875 hρ hρr (by linarith) hc

theorem cov873 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448325389/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896666399/2621440000 : ℝ) with hb | hb
  · exact ival (1448325389/1310720000 : ℝ) (2896666399/2621440000 : ℝ) (791469207/262144000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov874 hρ hρr (by linarith) hc

theorem cov872 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896635157/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448325389/1310720000 : ℝ) with hb | hb
  · exact ival (2896635157/2621440000 : ℝ) (1448325389/1310720000 : ℝ) (7914707691/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov873 hρ hρr (by linarith) hc

theorem cov871 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181038721/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896635157/2621440000 : ℝ) with hb | hb
  · exact ival (181038721/163840000 : ℝ) (2896635157/2621440000 : ℝ) (494670207/163840000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov872 hρ hρr (by linarith) hc

theorem cov870 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579320783/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181038721/163840000 : ℝ) with hb | hb
  · exact ival (579320783/524288000 : ℝ) (181038721/163840000 : ℝ) (7914738933/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov871 hρ hρr (by linarith) hc

theorem cov869 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448294147/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579320783/524288000 : ℝ) with hb | hb
  · exact ival (1448294147/1310720000 : ℝ) (579320783/524288000 : ℝ) (3957377277/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov870 hρ hρr (by linarith) hc

theorem cov868 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896572673/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448294147/1310720000 : ℝ) with hb | hb
  · exact ival (2896572673/2621440000 : ℝ) (1448294147/1310720000 : ℝ) (316590807/104857600 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov869 hρ hρr (by linarith) hc

theorem cov867 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724139263/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896572673/2621440000 : ℝ) with hb | hb
  · exact ival (724139263/655360000 : ℝ) (2896572673/2621440000 : ℝ) (1978696449/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov868 hρ hρr (by linarith) hc

theorem cov866 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896541431/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724139263/655360000 : ℝ) with hb | hb
  · exact ival (2896541431/2621440000 : ℝ) (724139263/655360000 : ℝ) (7914801417/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov867 hρ hρr (by linarith) hc

theorem cov865 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289652581/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896541431/2621440000 : ℝ) with hb | hb
  · exact ival (289652581/262144000 : ℝ) (2896541431/2621440000 : ℝ) (3957408519/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov866 hρ hρr (by linarith) hc

theorem cov864 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896510189/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289652581/262144000 : ℝ) with hb | hb
  · exact ival (2896510189/2621440000 : ℝ) (289652581/262144000 : ℝ) (7914832659/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov865 hρ hρr (by linarith) hc

theorem cov863 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362061821/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896510189/2621440000 : ℝ) with hb | hb
  · exact ival (362061821/327680000 : ℝ) (2896510189/2621440000 : ℝ) (197871207/65536000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov864 hρ hρr (by linarith) hc

theorem cov862 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896478947/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362061821/327680000 : ℝ) with hb | hb
  · exact ival (2896478947/2621440000 : ℝ) (362061821/327680000 : ℝ) (7914863901/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov863 hρ hρr (by linarith) hc

theorem cov861 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448231663/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896478947/2621440000 : ℝ) with hb | hb
  · exact ival (1448231663/1310720000 : ℝ) (2896478947/2621440000 : ℝ) (3957439761/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov862 hρ hρr (by linarith) hc

theorem cov860 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579289541/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448231663/1310720000 : ℝ) with hb | hb
  · exact ival (579289541/524288000 : ℝ) (1448231663/1310720000 : ℝ) (7914895143/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov861 hρ hρr (by linarith) hc

theorem cov859 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724108021/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579289541/524288000 : ℝ) with hb | hb
  · exact ival (724108021/655360000 : ℝ) (579289541/524288000 : ℝ) (1978727691/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov860 hρ hρr (by linarith) hc

theorem cov858 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896416463/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724108021/655360000 : ℝ) with hb | hb
  · exact ival (2896416463/2621440000 : ℝ) (724108021/655360000 : ℝ) (1582985277/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov859 hρ hρr (by linarith) hc

theorem cov857 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448200421/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896416463/2621440000 : ℝ) with hb | hb
  · exact ival (1448200421/1310720000 : ℝ) (2896416463/2621440000 : ℝ) (3957471003/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov858 hρ hρr (by linarith) hc

theorem cov856 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896385221/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448200421/1310720000 : ℝ) with hb | hb
  · exact ival (2896385221/2621440000 : ℝ) (1448200421/1310720000 : ℝ) (7914957627/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov857 hρ hρr (by linarith) hc

theorem cov855 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1810231/1638400 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896385221/2621440000 : ℝ) with hb | hb
  · exact ival (1810231/1638400 : ℝ) (2896385221/2621440000 : ℝ) (123671457/40960000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov856 hρ hρr (by linarith) hc

theorem cov854 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896353979/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1810231/1638400 : ℝ) with hb | hb
  · exact ival (2896353979/2621440000 : ℝ) (1810231/1638400 : ℝ) (7914988869/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov855 hρ hρr (by linarith) hc

theorem cov853 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448169179/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896353979/2621440000 : ℝ) with hb | hb
  · exact ival (1448169179/1310720000 : ℝ) (2896353979/2621440000 : ℝ) (791500449/262144000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov854 hρ hρr (by linarith) hc

theorem cov852 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896322737/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448169179/1310720000 : ℝ) with hb | hb
  · exact ival (2896322737/2621440000 : ℝ) (1448169179/1310720000 : ℝ) (7915020111/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov853 hρ hρr (by linarith) hc

theorem cov851 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724076779/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896322737/2621440000 : ℝ) with hb | hb
  · exact ival (724076779/655360000 : ℝ) (2896322737/2621440000 : ℝ) (1978758933/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov852 hρ hρr (by linarith) hc

theorem cov850 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579258299/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724076779/655360000 : ℝ) with hb | hb
  · exact ival (579258299/524288000 : ℝ) (724076779/655360000 : ℝ) (7915051353/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov851 hρ hρr (by linarith) hc

theorem cov849 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448137937/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579258299/524288000 : ℝ) with hb | hb
  · exact ival (1448137937/1310720000 : ℝ) (579258299/524288000 : ℝ) (3957533487/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov850 hρ hρr (by linarith) hc

theorem cov848 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896260253/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448137937/1310720000 : ℝ) with hb | hb
  · exact ival (2896260253/2621440000 : ℝ) (1448137937/1310720000 : ℝ) (1583016519/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov849 hρ hρr (by linarith) hc

theorem cov847 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362030579/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896260253/2621440000 : ℝ) with hb | hb
  · exact ival (362030579/327680000 : ℝ) (2896260253/2621440000 : ℝ) (989387277/327680000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov848 hρ hρr (by linarith) hc

theorem cov846 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896229011/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362030579/327680000 : ℝ) with hb | hb
  · exact ival (2896229011/2621440000 : ℝ) (362030579/327680000 : ℝ) (7915113837/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov847 hρ hρr (by linarith) hc

theorem cov845 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289621339/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896229011/2621440000 : ℝ) with hb | hb
  · exact ival (289621339/262144000 : ℝ) (2896229011/2621440000 : ℝ) (3957564729/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov846 hρ hρr (by linarith) hc

theorem cov844 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896197769/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289621339/262144000 : ℝ) with hb | hb
  · exact ival (2896197769/2621440000 : ℝ) (289621339/262144000 : ℝ) (7915145079/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov845 hρ hρr (by linarith) hc

theorem cov843 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724045537/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896197769/2621440000 : ℝ) with hb | hb
  · exact ival (724045537/655360000 : ℝ) (2896197769/2621440000 : ℝ) (79151607/26214400 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov844 hρ hρr (by linarith) hc

theorem cov842 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896166527/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724045537/655360000 : ℝ) with hb | hb
  · exact ival (2896166527/2621440000 : ℝ) (724045537/655360000 : ℝ) (7915176321/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov843 hρ hρr (by linarith) hc

theorem cov841 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448075453/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896166527/2621440000 : ℝ) with hb | hb
  · exact ival (1448075453/1310720000 : ℝ) (2896166527/2621440000 : ℝ) (3957595971/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov842 hρ hρr (by linarith) hc

theorem cov840 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579227057/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448075453/1310720000 : ℝ) with hb | hb
  · exact ival (579227057/524288000 : ℝ) (1448075453/1310720000 : ℝ) (7915207563/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov841 hρ hρr (by linarith) hc

theorem cov839 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181007479/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579227057/524288000 : ℝ) with hb | hb
  · exact ival (181007479/163840000 : ℝ) (579227057/524288000 : ℝ) (494701449/163840000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov840 hρ hρr (by linarith) hc

theorem cov838 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896104043/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181007479/163840000 : ℝ) with hb | hb
  · exact ival (2896104043/2621440000 : ℝ) (181007479/163840000 : ℝ) (1583047761/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov839 hρ hρr (by linarith) hc

theorem cov837 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448044211/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896104043/2621440000 : ℝ) with hb | hb
  · exact ival (1448044211/1310720000 : ℝ) (2896104043/2621440000 : ℝ) (3957627213/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov838 hρ hρr (by linarith) hc

theorem cov836 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896072801/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448044211/1310720000 : ℝ) with hb | hb
  · exact ival (2896072801/2621440000 : ℝ) (1448044211/1310720000 : ℝ) (7915270047/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov837 hρ hρr (by linarith) hc

theorem cov835 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144802859/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896072801/2621440000 : ℝ) with hb | hb
  · exact ival (144802859/131072000 : ℝ) (2896072801/2621440000 : ℝ) (1978821417/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov836 hρ hρr (by linarith) hc

theorem cov834 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896041559/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144802859/131072000 : ℝ) with hb | hb
  · exact ival (2896041559/2621440000 : ℝ) (144802859/131072000 : ℝ) (7915301289/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov835 hρ hρr (by linarith) hc

theorem cov833 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448012969/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896041559/2621440000 : ℝ) with hb | hb
  · exact ival (1448012969/1310720000 : ℝ) (2896041559/2621440000 : ℝ) (791531691/262144000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov834 hρ hρr (by linarith) hc

theorem cov832 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2896010317/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448012969/1310720000 : ℝ) with hb | hb
  · exact ival (2896010317/2621440000 : ℝ) (1448012969/1310720000 : ℝ) (7915332531/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov833 hρ hρr (by linarith) hc

theorem cov831 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361999337/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2896010317/2621440000 : ℝ) with hb | hb
  · exact ival (361999337/327680000 : ℝ) (2896010317/2621440000 : ℝ) (989418519/327680000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov832 hρ hρr (by linarith) hc

theorem cov830 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115839163/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361999337/327680000 : ℝ) with hb | hb
  · exact ival (115839163/104857600 : ℝ) (361999337/327680000 : ℝ) (7915363773/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov831 hρ hρr (by linarith) hc

theorem cov829 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447981727/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115839163/104857600 : ℝ) with hb | hb
  · exact ival (1447981727/1310720000 : ℝ) (115839163/104857600 : ℝ) (3957689697/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov830 hρ hρr (by linarith) hc

theorem cov828 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895947833/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447981727/1310720000 : ℝ) with hb | hb
  · exact ival (2895947833/2621440000 : ℝ) (1447981727/1310720000 : ℝ) (1583079003/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov829 hρ hρr (by linarith) hc

theorem cov827 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723983053/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895947833/2621440000 : ℝ) with hb | hb
  · exact ival (723983053/655360000 : ℝ) (2895947833/2621440000 : ℝ) (1978852659/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov828 hρ hρr (by linarith) hc

theorem cov826 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895916591/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723983053/655360000 : ℝ) with hb | hb
  · exact ival (2895916591/2621440000 : ℝ) (723983053/655360000 : ℝ) (7915426257/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov827 hρ hρr (by linarith) hc

theorem cov825 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289590097/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895916591/2621440000 : ℝ) with hb | hb
  · exact ival (289590097/262144000 : ℝ) (2895916591/2621440000 : ℝ) (3957720939/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov826 hρ hρr (by linarith) hc

theorem cov824 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895885349/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289590097/262144000 : ℝ) with hb | hb
  · exact ival (2895885349/2621440000 : ℝ) (289590097/262144000 : ℝ) (7915457499/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov825 hρ hρr (by linarith) hc

theorem cov823 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90495929/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895885349/2621440000 : ℝ) with hb | hb
  · exact ival (90495929/81920000 : ℝ) (2895885349/2621440000 : ℝ) (49471707/16384000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov824 hρ hρr (by linarith) hc

theorem cov822 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895854107/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90495929/81920000 : ℝ) with hb | hb
  · exact ival (2895854107/2621440000 : ℝ) (90495929/81920000 : ℝ) (7915488741/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov823 hρ hρr (by linarith) hc

theorem cov821 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447919243/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895854107/2621440000 : ℝ) with hb | hb
  · exact ival (1447919243/1310720000 : ℝ) (2895854107/2621440000 : ℝ) (3957752181/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov822 hρ hρr (by linarith) hc

theorem cov820 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579164573/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447919243/1310720000 : ℝ) with hb | hb
  · exact ival (579164573/524288000 : ℝ) (1447919243/1310720000 : ℝ) (7915519983/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov821 hρ hρr (by linarith) hc

theorem cov819 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723951811/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579164573/524288000 : ℝ) with hb | hb
  · exact ival (723951811/655360000 : ℝ) (579164573/524288000 : ℝ) (1978883901/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov820 hρ hρr (by linarith) hc

theorem cov818 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895791623/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723951811/655360000 : ℝ) with hb | hb
  · exact ival (2895791623/2621440000 : ℝ) (723951811/655360000 : ℝ) (316622049/104857600 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov819 hρ hρr (by linarith) hc

theorem cov817 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447888001/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895791623/2621440000 : ℝ) with hb | hb
  · exact ival (1447888001/1310720000 : ℝ) (2895791623/2621440000 : ℝ) (3957783423/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov818 hρ hρr (by linarith) hc

theorem cov816 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895760381/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447888001/1310720000 : ℝ) with hb | hb
  · exact ival (2895760381/2621440000 : ℝ) (1447888001/1310720000 : ℝ) (7915582467/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov817 hρ hρr (by linarith) hc

theorem cov815 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72393619/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895760381/2621440000 : ℝ) with hb | hb
  · exact ival (72393619/65536000 : ℝ) (2895760381/2621440000 : ℝ) (989449761/327680000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov816 hρ hρr (by linarith) hc

theorem cov814 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895729139/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72393619/65536000 : ℝ) with hb | hb
  · exact ival (2895729139/2621440000 : ℝ) (72393619/65536000 : ℝ) (7915613709/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov815 hρ hρr (by linarith) hc

theorem cov813 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447856759/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895729139/2621440000 : ℝ) with hb | hb
  · exact ival (1447856759/1310720000 : ℝ) (2895729139/2621440000 : ℝ) (791562933/262144000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov814 hρ hρr (by linarith) hc

theorem cov812 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895697897/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447856759/1310720000 : ℝ) with hb | hb
  · exact ival (2895697897/2621440000 : ℝ) (1447856759/1310720000 : ℝ) (7915644951/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov813 hρ hρr (by linarith) hc

theorem cov811 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723920569/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895697897/2621440000 : ℝ) with hb | hb
  · exact ival (723920569/655360000 : ℝ) (2895697897/2621440000 : ℝ) (1978915143/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov812 hρ hρr (by linarith) hc

theorem cov810 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579133331/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723920569/655360000 : ℝ) with hb | hb
  · exact ival (579133331/524288000 : ℝ) (723920569/655360000 : ℝ) (7915676193/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov811 hρ hρr (by linarith) hc

theorem cov809 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447825517/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579133331/524288000 : ℝ) with hb | hb
  · exact ival (1447825517/1310720000 : ℝ) (579133331/524288000 : ℝ) (3957845907/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov810 hρ hρr (by linarith) hc

theorem cov808 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895635413/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447825517/1310720000 : ℝ) with hb | hb
  · exact ival (2895635413/2621440000 : ℝ) (1447825517/1310720000 : ℝ) (1583141487/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov809 hρ hρr (by linarith) hc

theorem cov807 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180976237/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895635413/2621440000 : ℝ) with hb | hb
  · exact ival (180976237/163840000 : ℝ) (2895635413/2621440000 : ℝ) (494732691/163840000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov808 hρ hρr (by linarith) hc

theorem cov806 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895604171/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180976237/163840000 : ℝ) with hb | hb
  · exact ival (2895604171/2621440000 : ℝ) (180976237/163840000 : ℝ) (7915738677/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov807 hρ hρr (by linarith) hc

theorem cov805 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57911771/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895604171/2621440000 : ℝ) with hb | hb
  · exact ival (57911771/52428800 : ℝ) (2895604171/2621440000 : ℝ) (3957877149/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov806 hρ hρr (by linarith) hc

theorem cov804 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895572929/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57911771/52428800 : ℝ) with hb | hb
  · exact ival (2895572929/2621440000 : ℝ) (57911771/52428800 : ℝ) (7915769919/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov805 hρ hρr (by linarith) hc

theorem cov803 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723889327/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895572929/2621440000 : ℝ) with hb | hb
  · exact ival (723889327/655360000 : ℝ) (2895572929/2621440000 : ℝ) (395789277/131072000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov804 hρ hρr (by linarith) hc

theorem cov802 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895541687/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723889327/655360000 : ℝ) with hb | hb
  · exact ival (2895541687/2621440000 : ℝ) (723889327/655360000 : ℝ) (7915801161/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov803 hρ hρr (by linarith) hc

theorem cov801 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447763033/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895541687/2621440000 : ℝ) with hb | hb
  · exact ival (1447763033/1310720000 : ℝ) (2895541687/2621440000 : ℝ) (3957908391/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov802 hρ hρr (by linarith) hc

theorem cov800 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579102089/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447763033/1310720000 : ℝ) with hb | hb
  · exact ival (579102089/524288000 : ℝ) (1447763033/1310720000 : ℝ) (7915832403/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov801 hρ hρr (by linarith) hc

theorem cov799 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361936853/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579102089/524288000 : ℝ) with hb | hb
  · exact ival (361936853/327680000 : ℝ) (579102089/524288000 : ℝ) (989481003/327680000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov800 hρ hρr (by linarith) hc

theorem cov798 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895479203/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361936853/327680000 : ℝ) with hb | hb
  · exact ival (2895479203/2621440000 : ℝ) (361936853/327680000 : ℝ) (1583172729/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov799 hρ hρr (by linarith) hc

theorem cov797 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447731791/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895479203/2621440000 : ℝ) with hb | hb
  · exact ival (1447731791/1310720000 : ℝ) (2895479203/2621440000 : ℝ) (3957939633/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov798 hρ hρr (by linarith) hc

theorem cov796 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895447961/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447731791/1310720000 : ℝ) with hb | hb
  · exact ival (2895447961/2621440000 : ℝ) (1447731791/1310720000 : ℝ) (7915894887/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov797 hρ hρr (by linarith) hc

theorem cov795 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144771617/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895447961/2621440000 : ℝ) with hb | hb
  · exact ival (144771617/131072000 : ℝ) (2895447961/2621440000 : ℝ) (1978977627/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov796 hρ hρr (by linarith) hc

theorem cov794 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895416719/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144771617/131072000 : ℝ) with hb | hb
  · exact ival (2895416719/2621440000 : ℝ) (144771617/131072000 : ℝ) (7915926129/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov795 hρ hρr (by linarith) hc

theorem cov793 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447700549/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895416719/2621440000 : ℝ) with hb | hb
  · exact ival (1447700549/1310720000 : ℝ) (2895416719/2621440000 : ℝ) (31663767/10485760 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov794 hρ hρr (by linarith) hc

theorem cov792 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895385477/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447700549/1310720000 : ℝ) with hb | hb
  · exact ival (2895385477/2621440000 : ℝ) (1447700549/1310720000 : ℝ) (7915957371/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov793 hρ hρr (by linarith) hc

theorem cov791 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22620077/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895385477/2621440000 : ℝ) with hb | hb
  · exact ival (22620077/20480000 : ℝ) (2895385477/2621440000 : ℝ) (61843539/20480000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov792 hρ hρr (by linarith) hc

theorem cov790 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579070847/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22620077/20480000 : ℝ) with hb | hb
  · exact ival (579070847/524288000 : ℝ) (22620077/20480000 : ℝ) (7915988613/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov791 hρ hρr (by linarith) hc

theorem cov789 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447669307/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579070847/524288000 : ℝ) with hb | hb
  · exact ival (1447669307/1310720000 : ℝ) (579070847/524288000 : ℝ) (3958002117/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov790 hρ hρr (by linarith) hc

theorem cov788 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895322993/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447669307/1310720000 : ℝ) with hb | hb
  · exact ival (2895322993/2621440000 : ℝ) (1447669307/1310720000 : ℝ) (1583203971/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov789 hρ hρr (by linarith) hc

theorem cov787 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723826843/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895322993/2621440000 : ℝ) with hb | hb
  · exact ival (723826843/655360000 : ℝ) (2895322993/2621440000 : ℝ) (1979008869/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov788 hρ hρr (by linarith) hc

theorem cov786 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895291751/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723826843/655360000 : ℝ) with hb | hb
  · exact ival (2895291751/2621440000 : ℝ) (723826843/655360000 : ℝ) (7916051097/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov787 hρ hρr (by linarith) hc

theorem cov785 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289527613/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895291751/2621440000 : ℝ) with hb | hb
  · exact ival (289527613/262144000 : ℝ) (2895291751/2621440000 : ℝ) (3958033359/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov786 hρ hρr (by linarith) hc

theorem cov784 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895260509/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289527613/262144000 : ℝ) with hb | hb
  · exact ival (2895260509/2621440000 : ℝ) (289527613/262144000 : ℝ) (7916082339/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov785 hρ hρr (by linarith) hc

theorem cov783 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361905611/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895260509/2621440000 : ℝ) with hb | hb
  · exact ival (361905611/327680000 : ℝ) (2895260509/2621440000 : ℝ) (197902449/65536000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov784 hρ hρr (by linarith) hc

theorem cov782 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895229267/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361905611/327680000 : ℝ) with hb | hb
  · exact ival (2895229267/2621440000 : ℝ) (361905611/327680000 : ℝ) (7916113581/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov783 hρ hρr (by linarith) hc

theorem cov781 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447606823/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895229267/2621440000 : ℝ) with hb | hb
  · exact ival (1447606823/1310720000 : ℝ) (2895229267/2621440000 : ℝ) (3958064601/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov782 hρ hρr (by linarith) hc

theorem cov780 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115807921/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447606823/1310720000 : ℝ) with hb | hb
  · exact ival (115807921/104857600 : ℝ) (1447606823/1310720000 : ℝ) (7916144823/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov781 hρ hρr (by linarith) hc

theorem cov779 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723795601/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115807921/104857600 : ℝ) with hb | hb
  · exact ival (723795601/655360000 : ℝ) (115807921/104857600 : ℝ) (1979040111/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov780 hρ hρr (by linarith) hc

theorem cov778 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895166783/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723795601/655360000 : ℝ) with hb | hb
  · exact ival (2895166783/2621440000 : ℝ) (723795601/655360000 : ℝ) (1583235213/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov779 hρ hρr (by linarith) hc

theorem cov777 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447575581/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895166783/2621440000 : ℝ) with hb | hb
  · exact ival (1447575581/1310720000 : ℝ) (2895166783/2621440000 : ℝ) (3958095843/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov778 hρ hρr (by linarith) hc

theorem cov776 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895135541/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447575581/1310720000 : ℝ) with hb | hb
  · exact ival (2895135541/2621440000 : ℝ) (1447575581/1310720000 : ℝ) (7916207307/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov777 hρ hρr (by linarith) hc

theorem cov775 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36188999/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895135541/2621440000 : ℝ) with hb | hb
  · exact ival (36188999/32768000 : ℝ) (2895135541/2621440000 : ℝ) (494763933/163840000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov776 hρ hρr (by linarith) hc

theorem cov774 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895104299/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36188999/32768000 : ℝ) with hb | hb
  · exact ival (2895104299/2621440000 : ℝ) (36188999/32768000 : ℝ) (7916238549/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov775 hρ hρr (by linarith) hc

theorem cov773 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447544339/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895104299/2621440000 : ℝ) with hb | hb
  · exact ival (1447544339/1310720000 : ℝ) (2895104299/2621440000 : ℝ) (791625417/262144000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov774 hρ hρr (by linarith) hc

theorem cov772 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895073057/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447544339/1310720000 : ℝ) with hb | hb
  · exact ival (2895073057/2621440000 : ℝ) (1447544339/1310720000 : ℝ) (7916269791/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov773 hρ hρr (by linarith) hc

theorem cov771 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723764359/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895073057/2621440000 : ℝ) with hb | hb
  · exact ival (723764359/655360000 : ℝ) (2895073057/2621440000 : ℝ) (1979071353/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov772 hρ hρr (by linarith) hc

theorem cov770 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579008363/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723764359/655360000 : ℝ) with hb | hb
  · exact ival (579008363/524288000 : ℝ) (723764359/655360000 : ℝ) (7916301033/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov771 hρ hρr (by linarith) hc

theorem cov769 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447513097/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579008363/524288000 : ℝ) with hb | hb
  · exact ival (1447513097/1310720000 : ℝ) (579008363/524288000 : ℝ) (3958158327/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov770 hρ hρr (by linarith) hc

theorem cov768 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2895010573/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447513097/1310720000 : ℝ) with hb | hb
  · exact ival (2895010573/2621440000 : ℝ) (1447513097/1310720000 : ℝ) (316653291/104857600 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov769 hρ hρr (by linarith) hc

theorem cov767 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361874369/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2895010573/2621440000 : ℝ) with hb | hb
  · exact ival (361874369/327680000 : ℝ) (2895010573/2621440000 : ℝ) (989543487/327680000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov768 hρ hρr (by linarith) hc

theorem cov766 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894979331/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361874369/327680000 : ℝ) with hb | hb
  · exact ival (2894979331/2621440000 : ℝ) (361874369/327680000 : ℝ) (7916363517/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov767 hρ hρr (by linarith) hc

theorem cov765 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289496371/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894979331/2621440000 : ℝ) with hb | hb
  · exact ival (289496371/262144000 : ℝ) (2894979331/2621440000 : ℝ) (3958189569/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov766 hρ hρr (by linarith) hc

theorem cov764 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894948089/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289496371/262144000 : ℝ) with hb | hb
  · exact ival (2894948089/2621440000 : ℝ) (289496371/262144000 : ℝ) (7916394759/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov765 hρ hρr (by linarith) hc

theorem cov763 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723733117/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894948089/2621440000 : ℝ) with hb | hb
  · exact ival (723733117/655360000 : ℝ) (2894948089/2621440000 : ℝ) (395820519/131072000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov764 hρ hρr (by linarith) hc

theorem cov762 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894916847/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723733117/655360000 : ℝ) with hb | hb
  · exact ival (2894916847/2621440000 : ℝ) (723733117/655360000 : ℝ) (7916426001/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov763 hρ hρr (by linarith) hc

theorem cov761 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447450613/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894916847/2621440000 : ℝ) with hb | hb
  · exact ival (1447450613/1310720000 : ℝ) (2894916847/2621440000 : ℝ) (3958220811/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov762 hρ hρr (by linarith) hc

theorem cov760 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578977121/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447450613/1310720000 : ℝ) with hb | hb
  · exact ival (578977121/524288000 : ℝ) (1447450613/1310720000 : ℝ) (7916457243/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov761 hρ hρr (by linarith) hc

theorem cov759 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90464687/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578977121/524288000 : ℝ) with hb | hb
  · exact ival (90464687/81920000 : ℝ) (578977121/524288000 : ℝ) (247389777/81920000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov760 hρ hρr (by linarith) hc

theorem cov758 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894854363/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90464687/81920000 : ℝ) with hb | hb
  · exact ival (2894854363/2621440000 : ℝ) (90464687/81920000 : ℝ) (1583297697/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov759 hρ hρr (by linarith) hc

theorem cov757 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447419371/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894854363/2621440000 : ℝ) with hb | hb
  · exact ival (1447419371/1310720000 : ℝ) (2894854363/2621440000 : ℝ) (3958252053/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov758 hρ hρr (by linarith) hc

theorem cov756 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894823121/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447419371/1310720000 : ℝ) with hb | hb
  · exact ival (2894823121/2621440000 : ℝ) (1447419371/1310720000 : ℝ) (7916519727/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov757 hρ hρr (by linarith) hc

theorem cov755 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1157923/1048576 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894823121/2621440000 : ℝ) with hb | hb
  · exact ival (1157923/1048576 : ℝ) (2894823121/2621440000 : ℝ) (1979133837/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov756 hρ hρr (by linarith) hc

theorem cov754 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894791879/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1157923/1048576 : ℝ) with hb | hb
  · exact ival (2894791879/2621440000 : ℝ) (1157923/1048576 : ℝ) (7916550969/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov755 hρ hρr (by linarith) hc

theorem cov753 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447388129/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894791879/2621440000 : ℝ) with hb | hb
  · exact ival (1447388129/1310720000 : ℝ) (2894791879/2621440000 : ℝ) (791656659/262144000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov754 hρ hρr (by linarith) hc

theorem cov752 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894760637/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447388129/1310720000 : ℝ) with hb | hb
  · exact ival (2894760637/2621440000 : ℝ) (1447388129/1310720000 : ℝ) (7916582211/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov753 hρ hρr (by linarith) hc

theorem cov751 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361843127/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894760637/2621440000 : ℝ) with hb | hb
  · exact ival (361843127/327680000 : ℝ) (2894760637/2621440000 : ℝ) (989574729/327680000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov752 hρ hρr (by linarith) hc

theorem cov750 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578945879/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361843127/327680000 : ℝ) with hb | hb
  · exact ival (578945879/524288000 : ℝ) (361843127/327680000 : ℝ) (7916613453/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov751 hρ hρr (by linarith) hc

theorem cov749 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447356887/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578945879/524288000 : ℝ) with hb | hb
  · exact ival (1447356887/1310720000 : ℝ) (578945879/524288000 : ℝ) (3958314537/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov750 hρ hρr (by linarith) hc

theorem cov748 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894698153/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447356887/1310720000 : ℝ) with hb | hb
  · exact ival (2894698153/2621440000 : ℝ) (1447356887/1310720000 : ℝ) (1583328939/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov749 hρ hρr (by linarith) hc

theorem cov747 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723670633/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894698153/2621440000 : ℝ) with hb | hb
  · exact ival (723670633/655360000 : ℝ) (2894698153/2621440000 : ℝ) (1979165079/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov748 hρ hρr (by linarith) hc

theorem cov746 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894666911/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723670633/655360000 : ℝ) with hb | hb
  · exact ival (2894666911/2621440000 : ℝ) (723670633/655360000 : ℝ) (7916675937/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov747 hρ hρr (by linarith) hc

theorem cov745 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289465129/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894666911/2621440000 : ℝ) with hb | hb
  · exact ival (289465129/262144000 : ℝ) (2894666911/2621440000 : ℝ) (3958345779/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov746 hρ hρr (by linarith) hc

theorem cov744 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894635669/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289465129/262144000 : ℝ) with hb | hb
  · exact ival (2894635669/2621440000 : ℝ) (289465129/262144000 : ℝ) (7916707179/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov745 hρ hρr (by linarith) hc

theorem cov743 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180913753/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894635669/2621440000 : ℝ) with hb | hb
  · exact ival (180913753/163840000 : ℝ) (2894635669/2621440000 : ℝ) (19791807/6553600 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov744 hρ hρr (by linarith) hc

theorem cov742 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894604427/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180913753/163840000 : ℝ) with hb | hb
  · exact ival (2894604427/2621440000 : ℝ) (180913753/163840000 : ℝ) (7916738421/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov743 hρ hρr (by linarith) hc

theorem cov741 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447294403/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894604427/2621440000 : ℝ) with hb | hb
  · exact ival (1447294403/1310720000 : ℝ) (2894604427/2621440000 : ℝ) (3958377021/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov742 hρ hρr (by linarith) hc

theorem cov740 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578914637/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447294403/1310720000 : ℝ) with hb | hb
  · exact ival (578914637/524288000 : ℝ) (1447294403/1310720000 : ℝ) (7916769663/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov741 hρ hρr (by linarith) hc

theorem cov739 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723639391/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578914637/524288000 : ℝ) with hb | hb
  · exact ival (723639391/655360000 : ℝ) (578914637/524288000 : ℝ) (1979196321/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov740 hρ hρr (by linarith) hc

theorem cov738 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894541943/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723639391/655360000 : ℝ) with hb | hb
  · exact ival (2894541943/2621440000 : ℝ) (723639391/655360000 : ℝ) (1583360181/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov739 hρ hρr (by linarith) hc

theorem cov737 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447263161/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894541943/2621440000 : ℝ) with hb | hb
  · exact ival (1447263161/1310720000 : ℝ) (2894541943/2621440000 : ℝ) (3958408263/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov738 hρ hρr (by linarith) hc

theorem cov736 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894510701/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447263161/1310720000 : ℝ) with hb | hb
  · exact ival (2894510701/2621440000 : ℝ) (1447263161/1310720000 : ℝ) (7916832147/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov737 hρ hρr (by linarith) hc

theorem cov735 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72362377/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894510701/2621440000 : ℝ) with hb | hb
  · exact ival (72362377/65536000 : ℝ) (2894510701/2621440000 : ℝ) (989605971/327680000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov736 hρ hρr (by linarith) hc

theorem cov734 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894479459/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72362377/65536000 : ℝ) with hb | hb
  · exact ival (2894479459/2621440000 : ℝ) (72362377/65536000 : ℝ) (7916863389/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov735 hρ hρr (by linarith) hc

theorem cov733 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447231919/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894479459/2621440000 : ℝ) with hb | hb
  · exact ival (1447231919/1310720000 : ℝ) (2894479459/2621440000 : ℝ) (791687901/262144000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov734 hρ hρr (by linarith) hc

theorem cov732 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894448217/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447231919/1310720000 : ℝ) with hb | hb
  · exact ival (2894448217/2621440000 : ℝ) (1447231919/1310720000 : ℝ) (7916894631/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov733 hρ hρr (by linarith) hc

theorem cov731 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723608149/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894448217/2621440000 : ℝ) with hb | hb
  · exact ival (723608149/655360000 : ℝ) (2894448217/2621440000 : ℝ) (1979227563/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov732 hρ hρr (by linarith) hc

theorem cov730 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115776679/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723608149/655360000 : ℝ) with hb | hb
  · exact ival (115776679/104857600 : ℝ) (723608149/655360000 : ℝ) (7916925873/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov731 hρ hρr (by linarith) hc

theorem cov729 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447200677/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115776679/104857600 : ℝ) with hb | hb
  · exact ival (1447200677/1310720000 : ℝ) (115776679/104857600 : ℝ) (3958470747/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov730 hρ hρr (by linarith) hc

theorem cov728 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894385733/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447200677/1310720000 : ℝ) with hb | hb
  · exact ival (2894385733/2621440000 : ℝ) (1447200677/1310720000 : ℝ) (1583391423/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov729 hρ hρr (by linarith) hc

theorem cov727 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45224533/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894385733/2621440000 : ℝ) with hb | hb
  · exact ival (45224533/40960000 : ℝ) (2894385733/2621440000 : ℝ) (123702699/40960000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov728 hρ hρr (by linarith) hc

theorem cov726 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894354491/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45224533/40960000 : ℝ) with hb | hb
  · exact ival (2894354491/2621440000 : ℝ) (45224533/40960000 : ℝ) (7916988357/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov727 hρ hρr (by linarith) hc

theorem cov725 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289433887/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894354491/2621440000 : ℝ) with hb | hb
  · exact ival (289433887/262144000 : ℝ) (2894354491/2621440000 : ℝ) (3958501989/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov726 hρ hρr (by linarith) hc

theorem cov724 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894323249/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289433887/262144000 : ℝ) with hb | hb
  · exact ival (2894323249/2621440000 : ℝ) (289433887/262144000 : ℝ) (7917019599/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov725 hρ hρr (by linarith) hc

theorem cov723 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723576907/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894323249/2621440000 : ℝ) with hb | hb
  · exact ival (723576907/655360000 : ℝ) (2894323249/2621440000 : ℝ) (395851761/131072000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov724 hρ hρr (by linarith) hc

theorem cov722 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894292007/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723576907/655360000 : ℝ) with hb | hb
  · exact ival (2894292007/2621440000 : ℝ) (723576907/655360000 : ℝ) (7917050841/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov723 hρ hρr (by linarith) hc

theorem cov721 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447138193/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894292007/2621440000 : ℝ) with hb | hb
  · exact ival (1447138193/1310720000 : ℝ) (2894292007/2621440000 : ℝ) (3958533231/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov722 hρ hρr (by linarith) hc

theorem cov720 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578852153/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447138193/1310720000 : ℝ) with hb | hb
  · exact ival (578852153/524288000 : ℝ) (1447138193/1310720000 : ℝ) (7917082083/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov721 hρ hρr (by linarith) hc

theorem cov719 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361780643/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578852153/524288000 : ℝ) with hb | hb
  · exact ival (361780643/327680000 : ℝ) (578852153/524288000 : ℝ) (989637213/327680000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov720 hρ hρr (by linarith) hc

theorem cov718 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894229523/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361780643/327680000 : ℝ) with hb | hb
  · exact ival (2894229523/2621440000 : ℝ) (361780643/327680000 : ℝ) (316684533/104857600 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov719 hρ hρr (by linarith) hc

theorem cov717 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447106951/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894229523/2621440000 : ℝ) with hb | hb
  · exact ival (1447106951/1310720000 : ℝ) (2894229523/2621440000 : ℝ) (3958564473/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov718 hρ hρr (by linarith) hc

theorem cov716 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894198281/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447106951/1310720000 : ℝ) with hb | hb
  · exact ival (2894198281/2621440000 : ℝ) (1447106951/1310720000 : ℝ) (7917144567/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov717 hρ hρr (by linarith) hc

theorem cov715 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144709133/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894198281/2621440000 : ℝ) with hb | hb
  · exact ival (144709133/131072000 : ℝ) (2894198281/2621440000 : ℝ) (1979290047/655360000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov716 hρ hρr (by linarith) hc

theorem cov714 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894167039/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144709133/131072000 : ℝ) with hb | hb
  · exact ival (2894167039/2621440000 : ℝ) (144709133/131072000 : ℝ) (7917175809/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov715 hρ hρr (by linarith) hc

theorem cov713 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447075709/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894167039/2621440000 : ℝ) with hb | hb
  · exact ival (1447075709/1310720000 : ℝ) (2894167039/2621440000 : ℝ) (791719143/262144000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov714 hρ hρr (by linarith) hc

theorem cov712 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894135797/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447075709/1310720000 : ℝ) with hb | hb
  · exact ival (2894135797/2621440000 : ℝ) (1447075709/1310720000 : ℝ) (7917207051/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov713 hρ hρr (by linarith) hc

theorem cov711 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180882511/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894135797/2621440000 : ℝ) with hb | hb
  · exact ival (180882511/163840000 : ℝ) (2894135797/2621440000 : ℝ) (494826417/163840000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov712 hρ hρr (by linarith) hc

theorem cov710 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578820911/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180882511/163840000 : ℝ) with hb | hb
  · exact ival (578820911/524288000 : ℝ) (180882511/163840000 : ℝ) (7917238293/2621440000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov711 hρ hρr (by linarith) hc

theorem cov709 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1447044467/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578820911/524288000 : ℝ) with hb | hb
  · exact ival (1447044467/1310720000 : ℝ) (578820911/524288000 : ℝ) (3958626957/1310720000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov710 hρ hρr (by linarith) hc

theorem cov708 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894073313/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1447044467/1310720000 : ℝ) with hb | hb
  · exact ival (2894073313/2621440000 : ℝ) (1447044467/1310720000 : ℝ) (1583453907/524288000 : ℝ) (1131/1024 : ℝ) (773/256 : ℝ) (496928353/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov709 hρ hρr (by linarith) hc

theorem cov707 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723514423/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894073313/2621440000 : ℝ) with hb | hb
  · exact ival (723514423/655360000 : ℝ) (2894073313/2621440000 : ℝ) (1979321289/655360000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov708 hρ hρr (by linarith) hc

theorem cov706 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894042071/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723514423/655360000 : ℝ) with hb | hb
  · exact ival (2894042071/2621440000 : ℝ) (723514423/655360000 : ℝ) (7917300777/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov707 hρ hρr (by linarith) hc

theorem cov705 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57880529/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894042071/2621440000 : ℝ) with hb | hb
  · exact ival (57880529/52428800 : ℝ) (2894042071/2621440000 : ℝ) (3958658199/1310720000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov706 hρ hρr (by linarith) hc

theorem cov704 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2894010829/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57880529/52428800 : ℝ) with hb | hb
  · exact ival (2894010829/2621440000 : ℝ) (57880529/52428800 : ℝ) (7917332019/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov705 hρ hρr (by linarith) hc

theorem cov703 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361749401/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2894010829/2621440000 : ℝ) with hb | hb
  · exact ival (361749401/327680000 : ℝ) (2894010829/2621440000 : ℝ) (197933691/65536000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov704 hρ hρr (by linarith) hc

theorem cov702 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893979587/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361749401/327680000 : ℝ) with hb | hb
  · exact ival (2893979587/2621440000 : ℝ) (361749401/327680000 : ℝ) (7917363261/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov703 hρ hρr (by linarith) hc

theorem cov701 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446981983/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893979587/2621440000 : ℝ) with hb | hb
  · exact ival (1446981983/1310720000 : ℝ) (2893979587/2621440000 : ℝ) (3958689441/1310720000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov702 hρ hρr (by linarith) hc

theorem cov700 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578789669/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446981983/1310720000 : ℝ) with hb | hb
  · exact ival (578789669/524288000 : ℝ) (1446981983/1310720000 : ℝ) (7917394503/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov701 hρ hρr (by linarith) hc

theorem cov699 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723483181/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578789669/524288000 : ℝ) with hb | hb
  · exact ival (723483181/655360000 : ℝ) (578789669/524288000 : ℝ) (1979352531/655360000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov700 hρ hρr (by linarith) hc

theorem cov698 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893917103/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723483181/655360000 : ℝ) with hb | hb
  · exact ival (2893917103/2621440000 : ℝ) (723483181/655360000 : ℝ) (1583485149/524288000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov699 hρ hρr (by linarith) hc

theorem cov697 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446950741/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893917103/2621440000 : ℝ) with hb | hb
  · exact ival (1446950741/1310720000 : ℝ) (2893917103/2621440000 : ℝ) (3958720683/1310720000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov698 hρ hρr (by linarith) hc

theorem cov696 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893885861/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446950741/1310720000 : ℝ) with hb | hb
  · exact ival (2893885861/2621440000 : ℝ) (1446950741/1310720000 : ℝ) (7917456987/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov697 hρ hρr (by linarith) hc

theorem cov695 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (18086689/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893885861/2621440000 : ℝ) with hb | hb
  · exact ival (18086689/16384000 : ℝ) (2893885861/2621440000 : ℝ) (247421019/81920000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov696 hρ hρr (by linarith) hc

theorem cov694 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893854619/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (18086689/16384000 : ℝ) with hb | hb
  · exact ival (2893854619/2621440000 : ℝ) (18086689/16384000 : ℝ) (7917488229/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov695 hρ hρr (by linarith) hc

theorem cov693 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446919499/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893854619/2621440000 : ℝ) with hb | hb
  · exact ival (1446919499/1310720000 : ℝ) (2893854619/2621440000 : ℝ) (158350077/52428800 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov694 hρ hρr (by linarith) hc

theorem cov692 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893823377/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446919499/1310720000 : ℝ) with hb | hb
  · exact ival (2893823377/2621440000 : ℝ) (1446919499/1310720000 : ℝ) (7917519471/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov693 hρ hρr (by linarith) hc

theorem cov691 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723451939/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893823377/2621440000 : ℝ) with hb | hb
  · exact ival (723451939/655360000 : ℝ) (2893823377/2621440000 : ℝ) (1979383773/655360000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov692 hρ hρr (by linarith) hc

theorem cov690 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578758427/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723451939/655360000 : ℝ) with hb | hb
  · exact ival (578758427/524288000 : ℝ) (723451939/655360000 : ℝ) (7917550713/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov691 hρ hρr (by linarith) hc

theorem cov689 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446888257/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578758427/524288000 : ℝ) with hb | hb
  · exact ival (1446888257/1310720000 : ℝ) (578758427/524288000 : ℝ) (3958783167/1310720000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov690 hρ hρr (by linarith) hc

theorem cov688 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893760893/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446888257/1310720000 : ℝ) with hb | hb
  · exact ival (2893760893/2621440000 : ℝ) (1446888257/1310720000 : ℝ) (1583516391/524288000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov689 hρ hρr (by linarith) hc

theorem cov687 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361718159/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893760893/2621440000 : ℝ) with hb | hb
  · exact ival (361718159/327680000 : ℝ) (2893760893/2621440000 : ℝ) (989699697/327680000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov688 hρ hρr (by linarith) hc

theorem cov686 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893729651/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361718159/327680000 : ℝ) with hb | hb
  · exact ival (2893729651/2621440000 : ℝ) (361718159/327680000 : ℝ) (7917613197/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov687 hρ hρr (by linarith) hc

theorem cov685 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289371403/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893729651/2621440000 : ℝ) with hb | hb
  · exact ival (289371403/262144000 : ℝ) (2893729651/2621440000 : ℝ) (3958814409/1310720000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov686 hρ hρr (by linarith) hc

theorem cov684 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893698409/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289371403/262144000 : ℝ) with hb | hb
  · exact ival (2893698409/2621440000 : ℝ) (289371403/262144000 : ℝ) (7917644439/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov685 hρ hρr (by linarith) hc

theorem cov683 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723420697/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893698409/2621440000 : ℝ) with hb | hb
  · exact ival (723420697/655360000 : ℝ) (2893698409/2621440000 : ℝ) (395883003/131072000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov684 hρ hρr (by linarith) hc

theorem cov682 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893667167/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723420697/655360000 : ℝ) with hb | hb
  · exact ival (2893667167/2621440000 : ℝ) (723420697/655360000 : ℝ) (7917675681/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov683 hρ hρr (by linarith) hc

theorem cov681 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446825773/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893667167/2621440000 : ℝ) with hb | hb
  · exact ival (1446825773/1310720000 : ℝ) (2893667167/2621440000 : ℝ) (3958845651/1310720000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov682 hρ hρr (by linarith) hc

theorem cov680 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115745437/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446825773/1310720000 : ℝ) with hb | hb
  · exact ival (115745437/104857600 : ℝ) (1446825773/1310720000 : ℝ) (7917706923/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov681 hρ hρr (by linarith) hc

theorem cov679 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180851269/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115745437/104857600 : ℝ) with hb | hb
  · exact ival (180851269/163840000 : ℝ) (115745437/104857600 : ℝ) (494857659/163840000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov680 hρ hρr (by linarith) hc

theorem cov678 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893604683/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180851269/163840000 : ℝ) with hb | hb
  · exact ival (2893604683/2621440000 : ℝ) (180851269/163840000 : ℝ) (1583547633/524288000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov679 hρ hρr (by linarith) hc

theorem cov677 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446794531/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893604683/2621440000 : ℝ) with hb | hb
  · exact ival (1446794531/1310720000 : ℝ) (2893604683/2621440000 : ℝ) (3958876893/1310720000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov678 hρ hρr (by linarith) hc

theorem cov676 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893573441/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446794531/1310720000 : ℝ) with hb | hb
  · exact ival (2893573441/2621440000 : ℝ) (1446794531/1310720000 : ℝ) (7917769407/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov677 hρ hρr (by linarith) hc

theorem cov675 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144677891/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893573441/2621440000 : ℝ) with hb | hb
  · exact ival (144677891/131072000 : ℝ) (2893573441/2621440000 : ℝ) (1979446257/655360000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov676 hρ hρr (by linarith) hc

theorem cov674 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893542199/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144677891/131072000 : ℝ) with hb | hb
  · exact ival (2893542199/2621440000 : ℝ) (144677891/131072000 : ℝ) (7917800649/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov675 hρ hρr (by linarith) hc

theorem cov673 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446763289/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893542199/2621440000 : ℝ) with hb | hb
  · exact ival (1446763289/1310720000 : ℝ) (2893542199/2621440000 : ℝ) (791781627/262144000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov674 hρ hρr (by linarith) hc

theorem cov672 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893510957/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446763289/1310720000 : ℝ) with hb | hb
  · exact ival (2893510957/2621440000 : ℝ) (1446763289/1310720000 : ℝ) (7917831891/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov673 hρ hρr (by linarith) hc

theorem cov671 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361686917/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893510957/2621440000 : ℝ) with hb | hb
  · exact ival (361686917/327680000 : ℝ) (2893510957/2621440000 : ℝ) (989730939/327680000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov672 hρ hρr (by linarith) hc

theorem cov670 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578695943/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361686917/327680000 : ℝ) with hb | hb
  · exact ival (578695943/524288000 : ℝ) (361686917/327680000 : ℝ) (7917863133/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov671 hρ hρr (by linarith) hc

theorem cov669 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446732047/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578695943/524288000 : ℝ) with hb | hb
  · exact ival (1446732047/1310720000 : ℝ) (578695943/524288000 : ℝ) (3958939377/1310720000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov670 hρ hρr (by linarith) hc

theorem cov668 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893448473/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446732047/1310720000 : ℝ) with hb | hb
  · exact ival (2893448473/2621440000 : ℝ) (1446732047/1310720000 : ℝ) (12668631/4194304 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov669 hρ hρr (by linarith) hc

theorem cov667 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723358213/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893448473/2621440000 : ℝ) with hb | hb
  · exact ival (723358213/655360000 : ℝ) (2893448473/2621440000 : ℝ) (1979477499/655360000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov668 hρ hρr (by linarith) hc

theorem cov666 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893417231/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723358213/655360000 : ℝ) with hb | hb
  · exact ival (2893417231/2621440000 : ℝ) (723358213/655360000 : ℝ) (7917925617/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov667 hρ hρr (by linarith) hc

theorem cov665 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289340161/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893417231/2621440000 : ℝ) with hb | hb
  · exact ival (289340161/262144000 : ℝ) (2893417231/2621440000 : ℝ) (3958970619/1310720000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov666 hρ hρr (by linarith) hc

theorem cov664 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893385989/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289340161/262144000 : ℝ) with hb | hb
  · exact ival (2893385989/2621440000 : ℝ) (289340161/262144000 : ℝ) (7917956859/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov665 hρ hρr (by linarith) hc

theorem cov663 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2825557/2560000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893385989/2621440000 : ℝ) with hb | hb
  · exact ival (2825557/2560000 : ℝ) (2893385989/2621440000 : ℝ) (1546479/512000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov664 hρ hρr (by linarith) hc

theorem cov662 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893354747/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2825557/2560000 : ℝ) with hb | hb
  · exact ival (2893354747/2621440000 : ℝ) (2825557/2560000 : ℝ) (7917988101/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov663 hρ hρr (by linarith) hc

theorem cov661 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446669563/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893354747/2621440000 : ℝ) with hb | hb
  · exact ival (1446669563/1310720000 : ℝ) (2893354747/2621440000 : ℝ) (3959001861/1310720000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov662 hρ hρr (by linarith) hc

theorem cov660 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578664701/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446669563/1310720000 : ℝ) with hb | hb
  · exact ival (578664701/524288000 : ℝ) (1446669563/1310720000 : ℝ) (7918019343/2621440000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov661 hρ hρr (by linarith) hc

theorem cov659 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723326971/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578664701/524288000 : ℝ) with hb | hb
  · exact ival (723326971/655360000 : ℝ) (578664701/524288000 : ℝ) (1979508741/655360000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov660 hρ hρr (by linarith) hc

theorem cov658 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893292263/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723326971/655360000 : ℝ) with hb | hb
  · exact ival (2893292263/2621440000 : ℝ) (723326971/655360000 : ℝ) (1583610117/524288000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov659 hρ hρr (by linarith) hc

theorem cov657 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446638321/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893292263/2621440000 : ℝ) with hb | hb
  · exact ival (1446638321/1310720000 : ℝ) (2893292263/2621440000 : ℝ) (3959033103/1310720000 : ℝ) (565/512 : ℝ) (773/256 : ℝ) (492505531/5000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov658 hρ hρr (by linarith) hc

theorem cov656 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893261021/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446638321/1310720000 : ℝ) with hb | hb
  · exact ival (2893261021/2621440000 : ℝ) (1446638321/1310720000 : ℝ) (7918081827/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov657 hρ hρr (by linarith) hc

theorem cov655 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14466227/13107200 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893261021/2621440000 : ℝ) with hb | hb
  · exact ival (14466227/13107200 : ℝ) (2893261021/2621440000 : ℝ) (989762181/327680000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov656 hρ hρr (by linarith) hc

theorem cov654 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893229779/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14466227/13107200 : ℝ) with hb | hb
  · exact ival (2893229779/2621440000 : ℝ) (14466227/13107200 : ℝ) (7918113069/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov655 hρ hρr (by linarith) hc

theorem cov653 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446607079/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893229779/2621440000 : ℝ) with hb | hb
  · exact ival (1446607079/1310720000 : ℝ) (2893229779/2621440000 : ℝ) (791812869/262144000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov654 hρ hρr (by linarith) hc

theorem cov652 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893198537/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446607079/1310720000 : ℝ) with hb | hb
  · exact ival (2893198537/2621440000 : ℝ) (1446607079/1310720000 : ℝ) (7918144311/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov653 hρ hρr (by linarith) hc

theorem cov651 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723295729/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893198537/2621440000 : ℝ) with hb | hb
  · exact ival (723295729/655360000 : ℝ) (2893198537/2621440000 : ℝ) (1979539983/655360000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov652 hρ hρr (by linarith) hc

theorem cov650 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578633459/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723295729/655360000 : ℝ) with hb | hb
  · exact ival (578633459/524288000 : ℝ) (723295729/655360000 : ℝ) (7918175553/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov651 hρ hρr (by linarith) hc

theorem cov649 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446575837/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578633459/524288000 : ℝ) with hb | hb
  · exact ival (1446575837/1310720000 : ℝ) (578633459/524288000 : ℝ) (3959095587/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov650 hρ hρr (by linarith) hc

theorem cov648 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893136053/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446575837/1310720000 : ℝ) with hb | hb
  · exact ival (2893136053/2621440000 : ℝ) (1446575837/1310720000 : ℝ) (1583641359/524288000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov649 hρ hρr (by linarith) hc

theorem cov647 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180820027/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893136053/2621440000 : ℝ) with hb | hb
  · exact ival (180820027/163840000 : ℝ) (2893136053/2621440000 : ℝ) (494888901/163840000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov648 hρ hρr (by linarith) hc

theorem cov646 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893104811/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180820027/163840000 : ℝ) with hb | hb
  · exact ival (2893104811/2621440000 : ℝ) (180820027/163840000 : ℝ) (7918238037/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov647 hρ hρr (by linarith) hc

theorem cov645 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289308919/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893104811/2621440000 : ℝ) with hb | hb
  · exact ival (289308919/262144000 : ℝ) (2893104811/2621440000 : ℝ) (3959126829/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov646 hρ hρr (by linarith) hc

theorem cov644 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893073569/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289308919/262144000 : ℝ) with hb | hb
  · exact ival (2893073569/2621440000 : ℝ) (289308919/262144000 : ℝ) (7918269279/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov645 hρ hρr (by linarith) hc

theorem cov643 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723264487/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893073569/2621440000 : ℝ) with hb | hb
  · exact ival (723264487/655360000 : ℝ) (2893073569/2621440000 : ℝ) (79182849/26214400 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov644 hρ hρr (by linarith) hc

theorem cov642 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2893042327/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723264487/655360000 : ℝ) with hb | hb
  · exact ival (2893042327/2621440000 : ℝ) (723264487/655360000 : ℝ) (7918300521/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov643 hρ hρr (by linarith) hc

theorem cov641 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446513353/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2893042327/2621440000 : ℝ) with hb | hb
  · exact ival (1446513353/1310720000 : ℝ) (2893042327/2621440000 : ℝ) (3959158071/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov642 hρ hρr (by linarith) hc

theorem cov640 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578602217/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446513353/1310720000 : ℝ) with hb | hb
  · exact ival (578602217/524288000 : ℝ) (1446513353/1310720000 : ℝ) (7918331763/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov641 hρ hρr (by linarith) hc

theorem cov639 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361624433/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578602217/524288000 : ℝ) with hb | hb
  · exact ival (361624433/327680000 : ℝ) (578602217/524288000 : ℝ) (989793423/327680000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov640 hρ hρr (by linarith) hc

theorem cov638 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892979843/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361624433/327680000 : ℝ) with hb | hb
  · exact ival (2892979843/2621440000 : ℝ) (361624433/327680000 : ℝ) (1583672601/524288000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov639 hρ hρr (by linarith) hc

theorem cov637 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446482111/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892979843/2621440000 : ℝ) with hb | hb
  · exact ival (1446482111/1310720000 : ℝ) (2892979843/2621440000 : ℝ) (3959189313/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov638 hρ hρr (by linarith) hc

theorem cov636 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892948601/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446482111/1310720000 : ℝ) with hb | hb
  · exact ival (2892948601/2621440000 : ℝ) (1446482111/1310720000 : ℝ) (7918394247/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov637 hρ hρr (by linarith) hc

theorem cov635 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144646649/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892948601/2621440000 : ℝ) with hb | hb
  · exact ival (144646649/131072000 : ℝ) (2892948601/2621440000 : ℝ) (1979602467/655360000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov636 hρ hρr (by linarith) hc

theorem cov634 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892917359/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144646649/131072000 : ℝ) with hb | hb
  · exact ival (2892917359/2621440000 : ℝ) (144646649/131072000 : ℝ) (7918425489/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov635 hρ hρr (by linarith) hc

theorem cov633 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446450869/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892917359/2621440000 : ℝ) with hb | hb
  · exact ival (1446450869/1310720000 : ℝ) (2892917359/2621440000 : ℝ) (791844111/262144000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov634 hρ hρr (by linarith) hc

theorem cov632 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892886117/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446450869/1310720000 : ℝ) with hb | hb
  · exact ival (2892886117/2621440000 : ℝ) (1446450869/1310720000 : ℝ) (7918456731/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov633 hρ hρr (by linarith) hc

theorem cov631 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90402203/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892886117/2621440000 : ℝ) with hb | hb
  · exact ival (90402203/81920000 : ℝ) (2892886117/2621440000 : ℝ) (247452261/81920000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov632 hρ hρr (by linarith) hc

theorem cov630 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23142839/20971520 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90402203/81920000 : ℝ) with hb | hb
  · exact ival (23142839/20971520 : ℝ) (90402203/81920000 : ℝ) (7918487973/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov631 hρ hρr (by linarith) hc

theorem cov629 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446419627/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23142839/20971520 : ℝ) with hb | hb
  · exact ival (1446419627/1310720000 : ℝ) (23142839/20971520 : ℝ) (3959251797/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov630 hρ hρr (by linarith) hc

theorem cov628 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892823633/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446419627/1310720000 : ℝ) with hb | hb
  · exact ival (2892823633/2621440000 : ℝ) (1446419627/1310720000 : ℝ) (1583703843/524288000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov629 hρ hρr (by linarith) hc

theorem cov627 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723202003/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892823633/2621440000 : ℝ) with hb | hb
  · exact ival (723202003/655360000 : ℝ) (2892823633/2621440000 : ℝ) (1979633709/655360000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov628 hρ hρr (by linarith) hc

theorem cov626 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892792391/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723202003/655360000 : ℝ) with hb | hb
  · exact ival (2892792391/2621440000 : ℝ) (723202003/655360000 : ℝ) (7918550457/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov627 hρ hρr (by linarith) hc

theorem cov625 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289277677/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892792391/2621440000 : ℝ) with hb | hb
  · exact ival (289277677/262144000 : ℝ) (2892792391/2621440000 : ℝ) (3959283039/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov626 hρ hρr (by linarith) hc

theorem cov624 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892761149/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289277677/262144000 : ℝ) with hb | hb
  · exact ival (2892761149/2621440000 : ℝ) (289277677/262144000 : ℝ) (7918581699/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov625 hρ hρr (by linarith) hc

theorem cov623 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361593191/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892761149/2621440000 : ℝ) with hb | hb
  · exact ival (361593191/327680000 : ℝ) (2892761149/2621440000 : ℝ) (197964933/65536000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov624 hρ hρr (by linarith) hc

theorem cov622 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892729907/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361593191/327680000 : ℝ) with hb | hb
  · exact ival (2892729907/2621440000 : ℝ) (361593191/327680000 : ℝ) (7918612941/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov623 hρ hρr (by linarith) hc

theorem cov621 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446357143/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892729907/2621440000 : ℝ) with hb | hb
  · exact ival (1446357143/1310720000 : ℝ) (2892729907/2621440000 : ℝ) (3959314281/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov622 hρ hρr (by linarith) hc

theorem cov620 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578539733/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446357143/1310720000 : ℝ) with hb | hb
  · exact ival (578539733/524288000 : ℝ) (1446357143/1310720000 : ℝ) (7918644183/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov621 hρ hρr (by linarith) hc

theorem cov619 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723170761/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578539733/524288000 : ℝ) with hb | hb
  · exact ival (723170761/655360000 : ℝ) (578539733/524288000 : ℝ) (1979664951/655360000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov620 hρ hρr (by linarith) hc

theorem cov618 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892667423/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723170761/655360000 : ℝ) with hb | hb
  · exact ival (2892667423/2621440000 : ℝ) (723170761/655360000 : ℝ) (316747017/104857600 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov619 hρ hρr (by linarith) hc

theorem cov617 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446325901/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892667423/2621440000 : ℝ) with hb | hb
  · exact ival (1446325901/1310720000 : ℝ) (2892667423/2621440000 : ℝ) (3959345523/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov618 hρ hρr (by linarith) hc

theorem cov616 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892636181/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446325901/1310720000 : ℝ) with hb | hb
  · exact ival (2892636181/2621440000 : ℝ) (1446325901/1310720000 : ℝ) (7918706667/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov617 hρ hρr (by linarith) hc

theorem cov615 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36157757/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892636181/2621440000 : ℝ) with hb | hb
  · exact ival (36157757/32768000 : ℝ) (2892636181/2621440000 : ℝ) (494920143/163840000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov616 hρ hρr (by linarith) hc

theorem cov614 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892604939/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36157757/32768000 : ℝ) with hb | hb
  · exact ival (2892604939/2621440000 : ℝ) (36157757/32768000 : ℝ) (7918737909/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov615 hρ hρr (by linarith) hc

theorem cov613 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446294659/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892604939/2621440000 : ℝ) with hb | hb
  · exact ival (1446294659/1310720000 : ℝ) (2892604939/2621440000 : ℝ) (791875353/262144000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov614 hρ hρr (by linarith) hc

theorem cov612 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892573697/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446294659/1310720000 : ℝ) with hb | hb
  · exact ival (2892573697/2621440000 : ℝ) (1446294659/1310720000 : ℝ) (7918769151/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov613 hρ hρr (by linarith) hc

theorem cov611 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723139519/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892573697/2621440000 : ℝ) with hb | hb
  · exact ival (723139519/655360000 : ℝ) (2892573697/2621440000 : ℝ) (1979696193/655360000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov612 hρ hρr (by linarith) hc

theorem cov610 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578508491/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723139519/655360000 : ℝ) with hb | hb
  · exact ival (578508491/524288000 : ℝ) (723139519/655360000 : ℝ) (7918800393/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov611 hρ hρr (by linarith) hc

theorem cov609 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446263417/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578508491/524288000 : ℝ) with hb | hb
  · exact ival (1446263417/1310720000 : ℝ) (578508491/524288000 : ℝ) (3959408007/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov610 hρ hρr (by linarith) hc

theorem cov608 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892511213/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446263417/1310720000 : ℝ) with hb | hb
  · exact ival (2892511213/2621440000 : ℝ) (1446263417/1310720000 : ℝ) (1583766327/524288000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov609 hρ hρr (by linarith) hc

theorem cov607 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361561949/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892511213/2621440000 : ℝ) with hb | hb
  · exact ival (361561949/327680000 : ℝ) (2892511213/2621440000 : ℝ) (989855907/327680000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov608 hρ hρr (by linarith) hc

theorem cov606 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892479971/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361561949/327680000 : ℝ) with hb | hb
  · exact ival (2892479971/2621440000 : ℝ) (361561949/327680000 : ℝ) (7918862877/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov607 hρ hρr (by linarith) hc

theorem cov605 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57849287/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892479971/2621440000 : ℝ) with hb | hb
  · exact ival (57849287/52428800 : ℝ) (2892479971/2621440000 : ℝ) (3959439249/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov606 hρ hρr (by linarith) hc

theorem cov604 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892448729/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57849287/52428800 : ℝ) with hb | hb
  · exact ival (2892448729/2621440000 : ℝ) (57849287/52428800 : ℝ) (7918894119/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov605 hρ hρr (by linarith) hc

theorem cov603 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723108277/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892448729/2621440000 : ℝ) with hb | hb
  · exact ival (723108277/655360000 : ℝ) (2892448729/2621440000 : ℝ) (395945487/131072000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov604 hρ hρr (by linarith) hc

theorem cov602 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892417487/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723108277/655360000 : ℝ) with hb | hb
  · exact ival (2892417487/2621440000 : ℝ) (723108277/655360000 : ℝ) (7918925361/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov603 hρ hρr (by linarith) hc

theorem cov601 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446200933/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892417487/2621440000 : ℝ) with hb | hb
  · exact ival (1446200933/1310720000 : ℝ) (2892417487/2621440000 : ℝ) (3959470491/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov602 hρ hρr (by linarith) hc

theorem cov600 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578477249/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446200933/1310720000 : ℝ) with hb | hb
  · exact ival (578477249/524288000 : ℝ) (1446200933/1310720000 : ℝ) (7918956603/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov601 hρ hρr (by linarith) hc

theorem cov599 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45193291/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578477249/524288000 : ℝ) with hb | hb
  · exact ival (45193291/40960000 : ℝ) (578477249/524288000 : ℝ) (123733941/40960000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov600 hρ hρr (by linarith) hc

theorem cov598 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892355003/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45193291/40960000 : ℝ) with hb | hb
  · exact ival (2892355003/2621440000 : ℝ) (45193291/40960000 : ℝ) (1583797569/524288000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov599 hρ hρr (by linarith) hc

theorem cov597 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446169691/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892355003/2621440000 : ℝ) with hb | hb
  · exact ival (1446169691/1310720000 : ℝ) (2892355003/2621440000 : ℝ) (3959501733/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov598 hρ hρr (by linarith) hc

theorem cov596 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892323761/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446169691/1310720000 : ℝ) with hb | hb
  · exact ival (2892323761/2621440000 : ℝ) (1446169691/1310720000 : ℝ) (7919019087/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov597 hρ hρr (by linarith) hc

theorem cov595 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144615407/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892323761/2621440000 : ℝ) with hb | hb
  · exact ival (144615407/131072000 : ℝ) (2892323761/2621440000 : ℝ) (1979758677/655360000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov596 hρ hρr (by linarith) hc

theorem cov594 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892292519/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144615407/131072000 : ℝ) with hb | hb
  · exact ival (2892292519/2621440000 : ℝ) (144615407/131072000 : ℝ) (7919050329/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov595 hρ hρr (by linarith) hc

theorem cov593 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446138449/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892292519/2621440000 : ℝ) with hb | hb
  · exact ival (1446138449/1310720000 : ℝ) (2892292519/2621440000 : ℝ) (158381319/52428800 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov594 hρ hρr (by linarith) hc

theorem cov592 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892261277/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446138449/1310720000 : ℝ) with hb | hb
  · exact ival (2892261277/2621440000 : ℝ) (1446138449/1310720000 : ℝ) (7919081571/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov593 hρ hρr (by linarith) hc

theorem cov591 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361530707/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892261277/2621440000 : ℝ) with hb | hb
  · exact ival (361530707/327680000 : ℝ) (2892261277/2621440000 : ℝ) (989887149/327680000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov592 hρ hρr (by linarith) hc

theorem cov590 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578446007/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361530707/327680000 : ℝ) with hb | hb
  · exact ival (578446007/524288000 : ℝ) (361530707/327680000 : ℝ) (7919112813/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov591 hρ hρr (by linarith) hc

theorem cov589 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446107207/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578446007/524288000 : ℝ) with hb | hb
  · exact ival (1446107207/1310720000 : ℝ) (578446007/524288000 : ℝ) (3959564217/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov590 hρ hρr (by linarith) hc

theorem cov588 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892198793/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446107207/1310720000 : ℝ) with hb | hb
  · exact ival (2892198793/2621440000 : ℝ) (1446107207/1310720000 : ℝ) (1583828811/524288000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov589 hρ hρr (by linarith) hc

theorem cov587 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723045793/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892198793/2621440000 : ℝ) with hb | hb
  · exact ival (723045793/655360000 : ℝ) (2892198793/2621440000 : ℝ) (1979789919/655360000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov588 hρ hρr (by linarith) hc

theorem cov586 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892167551/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723045793/655360000 : ℝ) with hb | hb
  · exact ival (2892167551/2621440000 : ℝ) (723045793/655360000 : ℝ) (7919175297/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov587 hρ hρr (by linarith) hc

theorem cov585 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289215193/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892167551/2621440000 : ℝ) with hb | hb
  · exact ival (289215193/262144000 : ℝ) (2892167551/2621440000 : ℝ) (3959595459/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov586 hρ hρr (by linarith) hc

theorem cov584 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892136309/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289215193/262144000 : ℝ) with hb | hb
  · exact ival (2892136309/2621440000 : ℝ) (289215193/262144000 : ℝ) (7919206539/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov585 hρ hρr (by linarith) hc

theorem cov583 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180757543/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892136309/2621440000 : ℝ) with hb | hb
  · exact ival (180757543/163840000 : ℝ) (2892136309/2621440000 : ℝ) (98990277/32768000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov584 hρ hρr (by linarith) hc

theorem cov582 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892105067/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180757543/163840000 : ℝ) with hb | hb
  · exact ival (2892105067/2621440000 : ℝ) (180757543/163840000 : ℝ) (7919237781/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov583 hρ hρr (by linarith) hc

theorem cov581 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446044723/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892105067/2621440000 : ℝ) with hb | hb
  · exact ival (1446044723/1310720000 : ℝ) (2892105067/2621440000 : ℝ) (3959626701/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov582 hρ hρr (by linarith) hc

theorem cov580 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115682953/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446044723/1310720000 : ℝ) with hb | hb
  · exact ival (115682953/104857600 : ℝ) (1446044723/1310720000 : ℝ) (7919269023/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov581 hρ hρr (by linarith) hc

theorem cov579 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (723014551/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115682953/104857600 : ℝ) with hb | hb
  · exact ival (723014551/655360000 : ℝ) (115682953/104857600 : ℝ) (1979821161/655360000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov580 hρ hρr (by linarith) hc

theorem cov578 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892042583/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (723014551/655360000 : ℝ) with hb | hb
  · exact ival (2892042583/2621440000 : ℝ) (723014551/655360000 : ℝ) (1583860053/524288000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov579 hρ hρr (by linarith) hc

theorem cov577 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1446013481/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892042583/2621440000 : ℝ) with hb | hb
  · exact ival (1446013481/1310720000 : ℝ) (2892042583/2621440000 : ℝ) (3959657943/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov578 hρ hρr (by linarith) hc

theorem cov576 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2892011341/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1446013481/1310720000 : ℝ) with hb | hb
  · exact ival (2892011341/2621440000 : ℝ) (1446013481/1310720000 : ℝ) (7919331507/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov577 hρ hρr (by linarith) hc

theorem cov575 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72299893/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2892011341/2621440000 : ℝ) with hb | hb
  · exact ival (72299893/65536000 : ℝ) (2892011341/2621440000 : ℝ) (989918391/327680000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov576 hρ hρr (by linarith) hc

theorem cov574 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891980099/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72299893/65536000 : ℝ) with hb | hb
  · exact ival (2891980099/2621440000 : ℝ) (72299893/65536000 : ℝ) (7919362749/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov575 hρ hρr (by linarith) hc

theorem cov573 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445982239/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891980099/2621440000 : ℝ) with hb | hb
  · exact ival (1445982239/1310720000 : ℝ) (2891980099/2621440000 : ℝ) (791937837/262144000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov574 hρ hρr (by linarith) hc

theorem cov572 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891948857/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445982239/1310720000 : ℝ) with hb | hb
  · exact ival (2891948857/2621440000 : ℝ) (1445982239/1310720000 : ℝ) (7919393991/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov573 hρ hρr (by linarith) hc

theorem cov571 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722983309/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891948857/2621440000 : ℝ) with hb | hb
  · exact ival (722983309/655360000 : ℝ) (2891948857/2621440000 : ℝ) (1979852403/655360000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov572 hρ hρr (by linarith) hc

theorem cov570 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578383523/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722983309/655360000 : ℝ) with hb | hb
  · exact ival (578383523/524288000 : ℝ) (722983309/655360000 : ℝ) (7919425233/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov571 hρ hρr (by linarith) hc

theorem cov569 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445950997/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578383523/524288000 : ℝ) with hb | hb
  · exact ival (1445950997/1310720000 : ℝ) (578383523/524288000 : ℝ) (3959720427/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov570 hρ hρr (by linarith) hc

theorem cov568 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891886373/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445950997/1310720000 : ℝ) with hb | hb
  · exact ival (2891886373/2621440000 : ℝ) (1445950997/1310720000 : ℝ) (316778259/104857600 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov569 hρ hρr (by linarith) hc

theorem cov567 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90370961/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891886373/2621440000 : ℝ) with hb | hb
  · exact ival (90370961/81920000 : ℝ) (2891886373/2621440000 : ℝ) (247483503/81920000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov568 hρ hρr (by linarith) hc

theorem cov566 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891855131/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90370961/81920000 : ℝ) with hb | hb
  · exact ival (2891855131/2621440000 : ℝ) (90370961/81920000 : ℝ) (7919487717/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov567 hρ hρr (by linarith) hc

theorem cov565 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289183951/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891855131/2621440000 : ℝ) with hb | hb
  · exact ival (289183951/262144000 : ℝ) (2891855131/2621440000 : ℝ) (3959751669/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov566 hρ hρr (by linarith) hc

theorem cov564 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891823889/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289183951/262144000 : ℝ) with hb | hb
  · exact ival (2891823889/2621440000 : ℝ) (289183951/262144000 : ℝ) (7919518959/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov565 hρ hρr (by linarith) hc

theorem cov563 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722952067/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891823889/2621440000 : ℝ) with hb | hb
  · exact ival (722952067/655360000 : ℝ) (2891823889/2621440000 : ℝ) (395976729/131072000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov564 hρ hρr (by linarith) hc

theorem cov562 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891792647/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722952067/655360000 : ℝ) with hb | hb
  · exact ival (2891792647/2621440000 : ℝ) (722952067/655360000 : ℝ) (7919550201/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov563 hρ hρr (by linarith) hc

theorem cov561 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445888513/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891792647/2621440000 : ℝ) with hb | hb
  · exact ival (1445888513/1310720000 : ℝ) (2891792647/2621440000 : ℝ) (3959782911/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov562 hρ hρr (by linarith) hc

theorem cov560 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578352281/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445888513/1310720000 : ℝ) with hb | hb
  · exact ival (578352281/524288000 : ℝ) (1445888513/1310720000 : ℝ) (7919581443/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov561 hρ hρr (by linarith) hc

theorem cov559 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361468223/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578352281/524288000 : ℝ) with hb | hb
  · exact ival (361468223/327680000 : ℝ) (578352281/524288000 : ℝ) (989949633/327680000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov560 hρ hρr (by linarith) hc

theorem cov558 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891730163/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361468223/327680000 : ℝ) with hb | hb
  · exact ival (2891730163/2621440000 : ℝ) (361468223/327680000 : ℝ) (1583922537/524288000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov559 hρ hρr (by linarith) hc

theorem cov557 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445857271/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891730163/2621440000 : ℝ) with hb | hb
  · exact ival (1445857271/1310720000 : ℝ) (2891730163/2621440000 : ℝ) (3959814153/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov558 hρ hρr (by linarith) hc

theorem cov556 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891698921/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445857271/1310720000 : ℝ) with hb | hb
  · exact ival (2891698921/2621440000 : ℝ) (1445857271/1310720000 : ℝ) (7919643927/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov557 hρ hρr (by linarith) hc

theorem cov555 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28916833/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891698921/2621440000 : ℝ) with hb | hb
  · exact ival (28916833/26214400 : ℝ) (2891698921/2621440000 : ℝ) (1979914887/655360000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov556 hρ hρr (by linarith) hc

theorem cov554 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891667679/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28916833/26214400 : ℝ) with hb | hb
  · exact ival (2891667679/2621440000 : ℝ) (28916833/26214400 : ℝ) (7919675169/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov555 hρ hρr (by linarith) hc

theorem cov553 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445826029/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891667679/2621440000 : ℝ) with hb | hb
  · exact ival (1445826029/1310720000 : ℝ) (2891667679/2621440000 : ℝ) (791969079/262144000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov554 hρ hρr (by linarith) hc

theorem cov552 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891636437/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445826029/1310720000 : ℝ) with hb | hb
  · exact ival (2891636437/2621440000 : ℝ) (1445826029/1310720000 : ℝ) (7919706411/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov553 hρ hρr (by linarith) hc

theorem cov551 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180726301/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891636437/2621440000 : ℝ) with hb | hb
  · exact ival (180726301/163840000 : ℝ) (2891636437/2621440000 : ℝ) (494982627/163840000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov552 hρ hρr (by linarith) hc

theorem cov550 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578321039/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180726301/163840000 : ℝ) with hb | hb
  · exact ival (578321039/524288000 : ℝ) (180726301/163840000 : ℝ) (7919737653/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov551 hρ hρr (by linarith) hc

theorem cov549 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445794787/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578321039/524288000 : ℝ) with hb | hb
  · exact ival (1445794787/1310720000 : ℝ) (578321039/524288000 : ℝ) (3959876637/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov550 hρ hρr (by linarith) hc

theorem cov548 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891573953/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445794787/1310720000 : ℝ) with hb | hb
  · exact ival (2891573953/2621440000 : ℝ) (1445794787/1310720000 : ℝ) (1583953779/524288000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov549 hρ hρr (by linarith) hc

theorem cov547 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722889583/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891573953/2621440000 : ℝ) with hb | hb
  · exact ival (722889583/655360000 : ℝ) (2891573953/2621440000 : ℝ) (1979946129/655360000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov548 hρ hρr (by linarith) hc

theorem cov546 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891542711/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722889583/655360000 : ℝ) with hb | hb
  · exact ival (2891542711/2621440000 : ℝ) (722889583/655360000 : ℝ) (7919800137/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov547 hρ hρr (by linarith) hc

theorem cov545 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289152709/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891542711/2621440000 : ℝ) with hb | hb
  · exact ival (289152709/262144000 : ℝ) (2891542711/2621440000 : ℝ) (3959907879/1310720000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov546 hρ hρr (by linarith) hc

theorem cov544 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891511469/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289152709/262144000 : ℝ) with hb | hb
  · exact ival (2891511469/2621440000 : ℝ) (289152709/262144000 : ℝ) (7919831379/2621440000 : ℝ) (565/512 : ℝ) (1547/512 : ℝ) (492505531/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov545 hρ hρr (by linarith) hc

theorem cov543 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361436981/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891511469/2621440000 : ℝ) with hb | hb
  · exact ival (361436981/327680000 : ℝ) (2891511469/2621440000 : ℝ) (7919847/2621440 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov544 hρ hρr (by linarith) hc

theorem cov542 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891480227/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361436981/327680000 : ℝ) with hb | hb
  · exact ival (2891480227/2621440000 : ℝ) (361436981/327680000 : ℝ) (7919862621/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov543 hρ hρr (by linarith) hc

theorem cov541 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445732303/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891480227/2621440000 : ℝ) with hb | hb
  · exact ival (1445732303/1310720000 : ℝ) (2891480227/2621440000 : ℝ) (3959939121/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov542 hρ hρr (by linarith) hc

theorem cov540 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578289797/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445732303/1310720000 : ℝ) with hb | hb
  · exact ival (578289797/524288000 : ℝ) (1445732303/1310720000 : ℝ) (7919893863/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov541 hρ hρr (by linarith) hc

theorem cov539 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722858341/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578289797/524288000 : ℝ) with hb | hb
  · exact ival (722858341/655360000 : ℝ) (578289797/524288000 : ℝ) (1979977371/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov540 hρ hρr (by linarith) hc

theorem cov538 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891417743/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722858341/655360000 : ℝ) with hb | hb
  · exact ival (2891417743/2621440000 : ℝ) (722858341/655360000 : ℝ) (1583985021/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov539 hρ hρr (by linarith) hc

theorem cov537 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445701061/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891417743/2621440000 : ℝ) with hb | hb
  · exact ival (1445701061/1310720000 : ℝ) (2891417743/2621440000 : ℝ) (3959970363/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov538 hρ hρr (by linarith) hc

theorem cov536 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891386501/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445701061/1310720000 : ℝ) with hb | hb
  · exact ival (2891386501/2621440000 : ℝ) (1445701061/1310720000 : ℝ) (7919956347/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov537 hρ hρr (by linarith) hc

theorem cov535 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4517767/4096000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891386501/2621440000 : ℝ) with hb | hb
  · exact ival (4517767/4096000 : ℝ) (2891386501/2621440000 : ℝ) (61874781/20480000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov536 hρ hρr (by linarith) hc

theorem cov534 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891355259/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4517767/4096000 : ℝ) with hb | hb
  · exact ival (2891355259/2621440000 : ℝ) (4517767/4096000 : ℝ) (7919987589/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov535 hρ hρr (by linarith) hc

theorem cov533 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445669819/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891355259/2621440000 : ℝ) with hb | hb
  · exact ival (1445669819/1310720000 : ℝ) (2891355259/2621440000 : ℝ) (792000321/262144000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov534 hρ hρr (by linarith) hc

theorem cov532 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891324017/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445669819/1310720000 : ℝ) with hb | hb
  · exact ival (2891324017/2621440000 : ℝ) (1445669819/1310720000 : ℝ) (7920018831/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov533 hρ hρr (by linarith) hc

theorem cov531 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722827099/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891324017/2621440000 : ℝ) with hb | hb
  · exact ival (722827099/655360000 : ℝ) (2891324017/2621440000 : ℝ) (1980008613/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov532 hρ hρr (by linarith) hc

theorem cov530 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115651711/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722827099/655360000 : ℝ) with hb | hb
  · exact ival (115651711/104857600 : ℝ) (722827099/655360000 : ℝ) (7920050073/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov531 hρ hρr (by linarith) hc

theorem cov529 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445638577/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115651711/104857600 : ℝ) with hb | hb
  · exact ival (1445638577/1310720000 : ℝ) (115651711/104857600 : ℝ) (3960032847/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov530 hρ hρr (by linarith) hc

theorem cov528 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891261533/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445638577/1310720000 : ℝ) with hb | hb
  · exact ival (2891261533/2621440000 : ℝ) (1445638577/1310720000 : ℝ) (1584016263/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov529 hρ hρr (by linarith) hc

theorem cov527 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361405739/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891261533/2621440000 : ℝ) with hb | hb
  · exact ival (361405739/327680000 : ℝ) (2891261533/2621440000 : ℝ) (990012117/327680000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov528 hρ hρr (by linarith) hc

theorem cov526 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891230291/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361405739/327680000 : ℝ) with hb | hb
  · exact ival (2891230291/2621440000 : ℝ) (361405739/327680000 : ℝ) (7920112557/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov527 hρ hρr (by linarith) hc

theorem cov525 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289121467/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891230291/2621440000 : ℝ) with hb | hb
  · exact ival (289121467/262144000 : ℝ) (2891230291/2621440000 : ℝ) (3960064089/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov526 hρ hρr (by linarith) hc

theorem cov524 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891199049/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289121467/262144000 : ℝ) with hb | hb
  · exact ival (2891199049/2621440000 : ℝ) (289121467/262144000 : ℝ) (7920143799/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov525 hρ hρr (by linarith) hc

theorem cov523 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722795857/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891199049/2621440000 : ℝ) with hb | hb
  · exact ival (722795857/655360000 : ℝ) (2891199049/2621440000 : ℝ) (396007971/131072000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov524 hρ hρr (by linarith) hc

theorem cov522 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891167807/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722795857/655360000 : ℝ) with hb | hb
  · exact ival (2891167807/2621440000 : ℝ) (722795857/655360000 : ℝ) (7920175041/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov523 hρ hρr (by linarith) hc

theorem cov521 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445576093/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891167807/2621440000 : ℝ) with hb | hb
  · exact ival (1445576093/1310720000 : ℝ) (2891167807/2621440000 : ℝ) (3960095331/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov522 hρ hρr (by linarith) hc

theorem cov520 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578227313/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445576093/1310720000 : ℝ) with hb | hb
  · exact ival (578227313/524288000 : ℝ) (1445576093/1310720000 : ℝ) (7920206283/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov521 hρ hρr (by linarith) hc

theorem cov519 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180695059/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578227313/524288000 : ℝ) with hb | hb
  · exact ival (180695059/163840000 : ℝ) (578227313/524288000 : ℝ) (495013869/163840000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov520 hρ hρr (by linarith) hc

theorem cov518 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891105323/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180695059/163840000 : ℝ) with hb | hb
  · exact ival (2891105323/2621440000 : ℝ) (180695059/163840000 : ℝ) (316809501/104857600 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov519 hρ hρr (by linarith) hc

theorem cov517 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445544851/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891105323/2621440000 : ℝ) with hb | hb
  · exact ival (1445544851/1310720000 : ℝ) (2891105323/2621440000 : ℝ) (3960126573/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov518 hρ hρr (by linarith) hc

theorem cov516 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891074081/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445544851/1310720000 : ℝ) with hb | hb
  · exact ival (2891074081/2621440000 : ℝ) (1445544851/1310720000 : ℝ) (7920268767/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov517 hρ hρr (by linarith) hc

theorem cov515 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144552923/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891074081/2621440000 : ℝ) with hb | hb
  · exact ival (144552923/131072000 : ℝ) (2891074081/2621440000 : ℝ) (1980071097/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov516 hρ hρr (by linarith) hc

theorem cov514 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891042839/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144552923/131072000 : ℝ) with hb | hb
  · exact ival (2891042839/2621440000 : ℝ) (144552923/131072000 : ℝ) (7920300009/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov515 hρ hρr (by linarith) hc

theorem cov513 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445513609/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891042839/2621440000 : ℝ) with hb | hb
  · exact ival (1445513609/1310720000 : ℝ) (2891042839/2621440000 : ℝ) (792031563/262144000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov514 hρ hρr (by linarith) hc

theorem cov512 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2891011597/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445513609/1310720000 : ℝ) with hb | hb
  · exact ival (2891011597/2621440000 : ℝ) (1445513609/1310720000 : ℝ) (7920331251/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov513 hρ hρr (by linarith) hc

theorem cov511 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361374497/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2891011597/2621440000 : ℝ) with hb | hb
  · exact ival (361374497/327680000 : ℝ) (2891011597/2621440000 : ℝ) (990043359/327680000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov512 hρ hρr (by linarith) hc

theorem cov510 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578196071/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361374497/327680000 : ℝ) with hb | hb
  · exact ival (578196071/524288000 : ℝ) (361374497/327680000 : ℝ) (7920362493/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov511 hρ hρr (by linarith) hc

theorem cov509 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445482367/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578196071/524288000 : ℝ) with hb | hb
  · exact ival (1445482367/1310720000 : ℝ) (578196071/524288000 : ℝ) (3960189057/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov510 hρ hρr (by linarith) hc

theorem cov508 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890949113/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445482367/1310720000 : ℝ) with hb | hb
  · exact ival (2890949113/2621440000 : ℝ) (1445482367/1310720000 : ℝ) (1584078747/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov509 hρ hρr (by linarith) hc

theorem cov507 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722733373/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890949113/2621440000 : ℝ) with hb | hb
  · exact ival (722733373/655360000 : ℝ) (2890949113/2621440000 : ℝ) (1980102339/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov508 hρ hρr (by linarith) hc

theorem cov506 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890917871/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722733373/655360000 : ℝ) with hb | hb
  · exact ival (2890917871/2621440000 : ℝ) (722733373/655360000 : ℝ) (7920424977/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov507 hρ hρr (by linarith) hc

theorem cov505 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11563609/10485760 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890917871/2621440000 : ℝ) with hb | hb
  · exact ival (11563609/10485760 : ℝ) (2890917871/2621440000 : ℝ) (3960220299/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov506 hρ hρr (by linarith) hc

theorem cov504 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890886629/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11563609/10485760 : ℝ) with hb | hb
  · exact ival (2890886629/2621440000 : ℝ) (11563609/10485760 : ℝ) (7920456219/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov505 hρ hρr (by linarith) hc

theorem cov503 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90339719/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890886629/2621440000 : ℝ) with hb | hb
  · exact ival (90339719/81920000 : ℝ) (2890886629/2621440000 : ℝ) (49502949/16384000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov504 hρ hρr (by linarith) hc

theorem cov502 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890855387/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90339719/81920000 : ℝ) with hb | hb
  · exact ival (2890855387/2621440000 : ℝ) (90339719/81920000 : ℝ) (7920487461/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov503 hρ hρr (by linarith) hc

theorem cov501 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445419883/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890855387/2621440000 : ℝ) with hb | hb
  · exact ival (1445419883/1310720000 : ℝ) (2890855387/2621440000 : ℝ) (3960251541/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov502 hρ hρr (by linarith) hc

theorem cov500 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578164829/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445419883/1310720000 : ℝ) with hb | hb
  · exact ival (578164829/524288000 : ℝ) (1445419883/1310720000 : ℝ) (7920518703/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov501 hρ hρr (by linarith) hc

theorem cov499 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722702131/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578164829/524288000 : ℝ) with hb | hb
  · exact ival (722702131/655360000 : ℝ) (578164829/524288000 : ℝ) (1980133581/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov500 hρ hρr (by linarith) hc

theorem cov498 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890792903/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722702131/655360000 : ℝ) with hb | hb
  · exact ival (2890792903/2621440000 : ℝ) (722702131/655360000 : ℝ) (1584109989/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov499 hρ hρr (by linarith) hc

theorem cov497 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445388641/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890792903/2621440000 : ℝ) with hb | hb
  · exact ival (1445388641/1310720000 : ℝ) (2890792903/2621440000 : ℝ) (3960282783/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov498 hρ hρr (by linarith) hc

theorem cov496 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890761661/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445388641/1310720000 : ℝ) with hb | hb
  · exact ival (2890761661/2621440000 : ℝ) (1445388641/1310720000 : ℝ) (7920581187/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov497 hρ hρr (by linarith) hc

theorem cov495 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72268651/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890761661/2621440000 : ℝ) with hb | hb
  · exact ival (72268651/65536000 : ℝ) (2890761661/2621440000 : ℝ) (990074601/327680000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov496 hρ hρr (by linarith) hc

theorem cov494 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890730419/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72268651/65536000 : ℝ) with hb | hb
  · exact ival (2890730419/2621440000 : ℝ) (72268651/65536000 : ℝ) (7920612429/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov495 hρ hρr (by linarith) hc

theorem cov493 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445357399/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890730419/2621440000 : ℝ) with hb | hb
  · exact ival (1445357399/1310720000 : ℝ) (2890730419/2621440000 : ℝ) (158412561/52428800 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov494 hρ hρr (by linarith) hc

theorem cov492 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890699177/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445357399/1310720000 : ℝ) with hb | hb
  · exact ival (2890699177/2621440000 : ℝ) (1445357399/1310720000 : ℝ) (7920643671/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov493 hρ hρr (by linarith) hc

theorem cov491 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722670889/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890699177/2621440000 : ℝ) with hb | hb
  · exact ival (722670889/655360000 : ℝ) (2890699177/2621440000 : ℝ) (1980164823/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov492 hρ hρr (by linarith) hc

theorem cov490 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578133587/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722670889/655360000 : ℝ) with hb | hb
  · exact ival (578133587/524288000 : ℝ) (722670889/655360000 : ℝ) (7920674913/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov491 hρ hρr (by linarith) hc

theorem cov489 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445326157/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578133587/524288000 : ℝ) with hb | hb
  · exact ival (1445326157/1310720000 : ℝ) (578133587/524288000 : ℝ) (3960345267/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov490 hρ hρr (by linarith) hc

theorem cov488 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890636693/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445326157/1310720000 : ℝ) with hb | hb
  · exact ival (2890636693/2621440000 : ℝ) (1445326157/1310720000 : ℝ) (1584141231/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov489 hρ hρr (by linarith) hc

theorem cov487 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180663817/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890636693/2621440000 : ℝ) with hb | hb
  · exact ival (180663817/163840000 : ℝ) (2890636693/2621440000 : ℝ) (495045111/163840000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov488 hρ hρr (by linarith) hc

theorem cov486 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890605451/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180663817/163840000 : ℝ) with hb | hb
  · exact ival (2890605451/2621440000 : ℝ) (180663817/163840000 : ℝ) (7920737397/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov487 hρ hρr (by linarith) hc

theorem cov485 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289058983/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890605451/2621440000 : ℝ) with hb | hb
  · exact ival (289058983/262144000 : ℝ) (2890605451/2621440000 : ℝ) (3960376509/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov486 hρ hρr (by linarith) hc

theorem cov484 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890574209/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289058983/262144000 : ℝ) with hb | hb
  · exact ival (2890574209/2621440000 : ℝ) (289058983/262144000 : ℝ) (7920768639/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov485 hρ hρr (by linarith) hc

theorem cov483 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722639647/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890574209/2621440000 : ℝ) with hb | hb
  · exact ival (722639647/655360000 : ℝ) (2890574209/2621440000 : ℝ) (396039213/131072000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov484 hρ hρr (by linarith) hc

theorem cov482 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890542967/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722639647/655360000 : ℝ) with hb | hb
  · exact ival (2890542967/2621440000 : ℝ) (722639647/655360000 : ℝ) (7920799881/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov483 hρ hρr (by linarith) hc

theorem cov481 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445263673/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890542967/2621440000 : ℝ) with hb | hb
  · exact ival (1445263673/1310720000 : ℝ) (2890542967/2621440000 : ℝ) (3960407751/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov482 hρ hρr (by linarith) hc

theorem cov480 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115620469/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445263673/1310720000 : ℝ) with hb | hb
  · exact ival (115620469/104857600 : ℝ) (1445263673/1310720000 : ℝ) (7920831123/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov481 hρ hρr (by linarith) hc

theorem cov479 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361312013/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115620469/104857600 : ℝ) with hb | hb
  · exact ival (361312013/327680000 : ℝ) (115620469/104857600 : ℝ) (990105843/327680000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov480 hρ hρr (by linarith) hc

theorem cov478 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890480483/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361312013/327680000 : ℝ) with hb | hb
  · exact ival (2890480483/2621440000 : ℝ) (361312013/327680000 : ℝ) (1584172473/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov479 hρ hρr (by linarith) hc

theorem cov477 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445232431/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890480483/2621440000 : ℝ) with hb | hb
  · exact ival (1445232431/1310720000 : ℝ) (2890480483/2621440000 : ℝ) (3960438993/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov478 hρ hρr (by linarith) hc

theorem cov476 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890449241/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445232431/1310720000 : ℝ) with hb | hb
  · exact ival (2890449241/2621440000 : ℝ) (1445232431/1310720000 : ℝ) (7920893607/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov477 hρ hρr (by linarith) hc

theorem cov475 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144521681/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890449241/2621440000 : ℝ) with hb | hb
  · exact ival (144521681/131072000 : ℝ) (2890449241/2621440000 : ℝ) (1980227307/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov476 hρ hρr (by linarith) hc

theorem cov474 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890417999/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144521681/131072000 : ℝ) with hb | hb
  · exact ival (2890417999/2621440000 : ℝ) (144521681/131072000 : ℝ) (7920924849/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov475 hρ hρr (by linarith) hc

theorem cov473 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445201189/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890417999/2621440000 : ℝ) with hb | hb
  · exact ival (1445201189/1310720000 : ℝ) (2890417999/2621440000 : ℝ) (792094047/262144000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov474 hρ hρr (by linarith) hc

theorem cov472 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890386757/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445201189/1310720000 : ℝ) with hb | hb
  · exact ival (2890386757/2621440000 : ℝ) (1445201189/1310720000 : ℝ) (7920956091/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov473 hρ hρr (by linarith) hc

theorem cov471 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45162049/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890386757/2621440000 : ℝ) with hb | hb
  · exact ival (45162049/40960000 : ℝ) (2890386757/2621440000 : ℝ) (123765183/40960000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov472 hρ hρr (by linarith) hc

theorem cov470 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578071103/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45162049/40960000 : ℝ) with hb | hb
  · exact ival (578071103/524288000 : ℝ) (45162049/40960000 : ℝ) (7920987333/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov471 hρ hρr (by linarith) hc

theorem cov469 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445169947/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578071103/524288000 : ℝ) with hb | hb
  · exact ival (1445169947/1310720000 : ℝ) (578071103/524288000 : ℝ) (3960501477/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov470 hρ hρr (by linarith) hc

theorem cov468 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890324273/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445169947/1310720000 : ℝ) with hb | hb
  · exact ival (2890324273/2621440000 : ℝ) (1445169947/1310720000 : ℝ) (316840743/104857600 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov469 hρ hρr (by linarith) hc

theorem cov467 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722577163/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890324273/2621440000 : ℝ) with hb | hb
  · exact ival (722577163/655360000 : ℝ) (2890324273/2621440000 : ℝ) (1980258549/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov468 hρ hρr (by linarith) hc

theorem cov466 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890293031/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722577163/655360000 : ℝ) with hb | hb
  · exact ival (2890293031/2621440000 : ℝ) (722577163/655360000 : ℝ) (7921049817/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov467 hρ hρr (by linarith) hc

theorem cov465 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289027741/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890293031/2621440000 : ℝ) with hb | hb
  · exact ival (289027741/262144000 : ℝ) (2890293031/2621440000 : ℝ) (3960532719/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov466 hρ hρr (by linarith) hc

theorem cov464 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890261789/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289027741/262144000 : ℝ) with hb | hb
  · exact ival (2890261789/2621440000 : ℝ) (289027741/262144000 : ℝ) (7921081059/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov465 hρ hρr (by linarith) hc

theorem cov463 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361280771/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890261789/2621440000 : ℝ) with hb | hb
  · exact ival (361280771/327680000 : ℝ) (2890261789/2621440000 : ℝ) (198027417/65536000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov464 hρ hρr (by linarith) hc

theorem cov462 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890230547/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361280771/327680000 : ℝ) with hb | hb
  · exact ival (2890230547/2621440000 : ℝ) (361280771/327680000 : ℝ) (7921112301/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov463 hρ hρr (by linarith) hc

theorem cov461 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445107463/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890230547/2621440000 : ℝ) with hb | hb
  · exact ival (1445107463/1310720000 : ℝ) (2890230547/2621440000 : ℝ) (3960563961/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov462 hρ hρr (by linarith) hc

theorem cov460 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578039861/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445107463/1310720000 : ℝ) with hb | hb
  · exact ival (578039861/524288000 : ℝ) (1445107463/1310720000 : ℝ) (7921143543/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov461 hρ hρr (by linarith) hc

theorem cov459 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722545921/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578039861/524288000 : ℝ) with hb | hb
  · exact ival (722545921/655360000 : ℝ) (578039861/524288000 : ℝ) (1980289791/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov460 hρ hρr (by linarith) hc

theorem cov458 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890168063/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722545921/655360000 : ℝ) with hb | hb
  · exact ival (2890168063/2621440000 : ℝ) (722545921/655360000 : ℝ) (1584234957/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov459 hρ hρr (by linarith) hc

theorem cov457 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445076221/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890168063/2621440000 : ℝ) with hb | hb
  · exact ival (1445076221/1310720000 : ℝ) (2890168063/2621440000 : ℝ) (3960595203/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov458 hρ hρr (by linarith) hc

theorem cov456 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890136821/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445076221/1310720000 : ℝ) with hb | hb
  · exact ival (2890136821/2621440000 : ℝ) (1445076221/1310720000 : ℝ) (7921206027/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov457 hρ hρr (by linarith) hc

theorem cov455 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7225303/6553600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890136821/2621440000 : ℝ) with hb | hb
  · exact ival (7225303/6553600 : ℝ) (2890136821/2621440000 : ℝ) (495076353/163840000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov456 hρ hρr (by linarith) hc

theorem cov454 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890105579/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7225303/6553600 : ℝ) with hb | hb
  · exact ival (2890105579/2621440000 : ℝ) (7225303/6553600 : ℝ) (7921237269/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov455 hρ hρr (by linarith) hc

theorem cov453 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445044979/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890105579/2621440000 : ℝ) with hb | hb
  · exact ival (1445044979/1310720000 : ℝ) (2890105579/2621440000 : ℝ) (792125289/262144000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov454 hρ hρr (by linarith) hc

theorem cov452 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890074337/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445044979/1310720000 : ℝ) with hb | hb
  · exact ival (2890074337/2621440000 : ℝ) (1445044979/1310720000 : ℝ) (7921268511/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov453 hρ hρr (by linarith) hc

theorem cov451 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722514679/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890074337/2621440000 : ℝ) with hb | hb
  · exact ival (722514679/655360000 : ℝ) (2890074337/2621440000 : ℝ) (1980321033/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov452 hρ hρr (by linarith) hc

theorem cov450 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (578008619/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722514679/655360000 : ℝ) with hb | hb
  · exact ival (578008619/524288000 : ℝ) (722514679/655360000 : ℝ) (7921299753/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov451 hρ hρr (by linarith) hc

theorem cov449 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1445013737/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (578008619/524288000 : ℝ) with hb | hb
  · exact ival (1445013737/1310720000 : ℝ) (578008619/524288000 : ℝ) (3960657687/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov450 hρ hρr (by linarith) hc

theorem cov448 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2890011853/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1445013737/1310720000 : ℝ) with hb | hb
  · exact ival (2890011853/2621440000 : ℝ) (1445013737/1310720000 : ℝ) (1584266199/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov449 hρ hρr (by linarith) hc

theorem cov447 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361249529/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2890011853/2621440000 : ℝ) with hb | hb
  · exact ival (361249529/327680000 : ℝ) (2890011853/2621440000 : ℝ) (990168327/327680000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov448 hρ hρr (by linarith) hc

theorem cov446 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889980611/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361249529/327680000 : ℝ) with hb | hb
  · exact ival (2889980611/2621440000 : ℝ) (361249529/327680000 : ℝ) (7921362237/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov447 hρ hρr (by linarith) hc

theorem cov445 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288996499/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889980611/2621440000 : ℝ) with hb | hb
  · exact ival (288996499/262144000 : ℝ) (2889980611/2621440000 : ℝ) (3960688929/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov446 hρ hρr (by linarith) hc

theorem cov444 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889949369/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288996499/262144000 : ℝ) with hb | hb
  · exact ival (2889949369/2621440000 : ℝ) (288996499/262144000 : ℝ) (7921393479/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov445 hρ hρr (by linarith) hc

theorem cov443 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722483437/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889949369/2621440000 : ℝ) with hb | hb
  · exact ival (722483437/655360000 : ℝ) (2889949369/2621440000 : ℝ) (79214091/26214400 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov444 hρ hρr (by linarith) hc

theorem cov442 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889918127/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722483437/655360000 : ℝ) with hb | hb
  · exact ival (2889918127/2621440000 : ℝ) (722483437/655360000 : ℝ) (7921424721/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov443 hρ hρr (by linarith) hc

theorem cov441 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444951253/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889918127/2621440000 : ℝ) with hb | hb
  · exact ival (1444951253/1310720000 : ℝ) (2889918127/2621440000 : ℝ) (3960720171/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov442 hρ hρr (by linarith) hc

theorem cov440 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577977377/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444951253/1310720000 : ℝ) with hb | hb
  · exact ival (577977377/524288000 : ℝ) (1444951253/1310720000 : ℝ) (7921455963/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov441 hρ hρr (by linarith) hc

theorem cov439 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90308477/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577977377/524288000 : ℝ) with hb | hb
  · exact ival (90308477/81920000 : ℝ) (577977377/524288000 : ℝ) (247545987/81920000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov440 hρ hρr (by linarith) hc

theorem cov438 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889855643/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90308477/81920000 : ℝ) with hb | hb
  · exact ival (2889855643/2621440000 : ℝ) (90308477/81920000 : ℝ) (1584297441/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov439 hρ hρr (by linarith) hc

theorem cov437 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444920011/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889855643/2621440000 : ℝ) with hb | hb
  · exact ival (1444920011/1310720000 : ℝ) (2889855643/2621440000 : ℝ) (3960751413/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov438 hρ hρr (by linarith) hc

theorem cov436 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889824401/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444920011/1310720000 : ℝ) with hb | hb
  · exact ival (2889824401/2621440000 : ℝ) (1444920011/1310720000 : ℝ) (7921518447/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov437 hρ hρr (by linarith) hc

theorem cov435 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144490439/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889824401/2621440000 : ℝ) with hb | hb
  · exact ival (144490439/131072000 : ℝ) (2889824401/2621440000 : ℝ) (1980383517/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov436 hρ hρr (by linarith) hc

theorem cov434 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889793159/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144490439/131072000 : ℝ) with hb | hb
  · exact ival (2889793159/2621440000 : ℝ) (144490439/131072000 : ℝ) (7921549689/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov435 hρ hρr (by linarith) hc

theorem cov433 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444888769/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889793159/2621440000 : ℝ) with hb | hb
  · exact ival (1444888769/1310720000 : ℝ) (2889793159/2621440000 : ℝ) (792156531/262144000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov434 hρ hρr (by linarith) hc

theorem cov432 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889761917/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444888769/1310720000 : ℝ) with hb | hb
  · exact ival (2889761917/2621440000 : ℝ) (1444888769/1310720000 : ℝ) (7921580931/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov433 hρ hρr (by linarith) hc

theorem cov431 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361218287/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889761917/2621440000 : ℝ) with hb | hb
  · exact ival (361218287/327680000 : ℝ) (2889761917/2621440000 : ℝ) (990199569/327680000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov432 hρ hρr (by linarith) hc

theorem cov430 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115589227/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361218287/327680000 : ℝ) with hb | hb
  · exact ival (115589227/104857600 : ℝ) (361218287/327680000 : ℝ) (7921612173/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov431 hρ hρr (by linarith) hc

theorem cov429 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444857527/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115589227/104857600 : ℝ) with hb | hb
  · exact ival (1444857527/1310720000 : ℝ) (115589227/104857600 : ℝ) (3960813897/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov430 hρ hρr (by linarith) hc

theorem cov428 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889699433/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444857527/1310720000 : ℝ) with hb | hb
  · exact ival (2889699433/2621440000 : ℝ) (1444857527/1310720000 : ℝ) (1584328683/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov429 hρ hρr (by linarith) hc

theorem cov427 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722420953/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889699433/2621440000 : ℝ) with hb | hb
  · exact ival (722420953/655360000 : ℝ) (2889699433/2621440000 : ℝ) (1980414759/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov428 hρ hρr (by linarith) hc

theorem cov426 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889668191/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722420953/655360000 : ℝ) with hb | hb
  · exact ival (2889668191/2621440000 : ℝ) (722420953/655360000 : ℝ) (7921674657/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov427 hρ hρr (by linarith) hc

theorem cov425 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288965257/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889668191/2621440000 : ℝ) with hb | hb
  · exact ival (288965257/262144000 : ℝ) (2889668191/2621440000 : ℝ) (3960845139/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov426 hρ hρr (by linarith) hc

theorem cov424 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889636949/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288965257/262144000 : ℝ) with hb | hb
  · exact ival (2889636949/2621440000 : ℝ) (288965257/262144000 : ℝ) (7921705899/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov425 hρ hρr (by linarith) hc

theorem cov423 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180601333/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889636949/2621440000 : ℝ) with hb | hb
  · exact ival (180601333/163840000 : ℝ) (2889636949/2621440000 : ℝ) (99021519/32768000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov424 hρ hρr (by linarith) hc

theorem cov422 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889605707/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180601333/163840000 : ℝ) with hb | hb
  · exact ival (2889605707/2621440000 : ℝ) (180601333/163840000 : ℝ) (7921737141/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov423 hρ hρr (by linarith) hc

theorem cov421 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444795043/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889605707/2621440000 : ℝ) with hb | hb
  · exact ival (1444795043/1310720000 : ℝ) (2889605707/2621440000 : ℝ) (3960876381/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov422 hρ hρr (by linarith) hc

theorem cov420 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577914893/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444795043/1310720000 : ℝ) with hb | hb
  · exact ival (577914893/524288000 : ℝ) (1444795043/1310720000 : ℝ) (7921768383/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov421 hρ hρr (by linarith) hc

theorem cov419 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722389711/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577914893/524288000 : ℝ) with hb | hb
  · exact ival (722389711/655360000 : ℝ) (577914893/524288000 : ℝ) (1980446001/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov420 hρ hρr (by linarith) hc

theorem cov418 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889543223/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722389711/655360000 : ℝ) with hb | hb
  · exact ival (2889543223/2621440000 : ℝ) (722389711/655360000 : ℝ) (63374397/20971520 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov419 hρ hρr (by linarith) hc

theorem cov417 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444763801/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889543223/2621440000 : ℝ) with hb | hb
  · exact ival (1444763801/1310720000 : ℝ) (2889543223/2621440000 : ℝ) (3960907623/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov418 hρ hρr (by linarith) hc

theorem cov416 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889511981/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444763801/1310720000 : ℝ) with hb | hb
  · exact ival (2889511981/2621440000 : ℝ) (1444763801/1310720000 : ℝ) (7921830867/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov417 hρ hρr (by linarith) hc

theorem cov415 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72237409/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889511981/2621440000 : ℝ) with hb | hb
  · exact ival (72237409/65536000 : ℝ) (2889511981/2621440000 : ℝ) (990230811/327680000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov416 hρ hρr (by linarith) hc

theorem cov414 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889480739/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72237409/65536000 : ℝ) with hb | hb
  · exact ival (2889480739/2621440000 : ℝ) (72237409/65536000 : ℝ) (7921862109/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov415 hρ hρr (by linarith) hc

theorem cov413 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444732559/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889480739/2621440000 : ℝ) with hb | hb
  · exact ival (1444732559/1310720000 : ℝ) (2889480739/2621440000 : ℝ) (792187773/262144000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov414 hρ hρr (by linarith) hc

theorem cov412 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889449497/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444732559/1310720000 : ℝ) with hb | hb
  · exact ival (2889449497/2621440000 : ℝ) (1444732559/1310720000 : ℝ) (7921893351/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov413 hρ hρr (by linarith) hc

theorem cov411 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722358469/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889449497/2621440000 : ℝ) with hb | hb
  · exact ival (722358469/655360000 : ℝ) (2889449497/2621440000 : ℝ) (1980477243/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov412 hρ hρr (by linarith) hc

theorem cov410 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577883651/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722358469/655360000 : ℝ) with hb | hb
  · exact ival (577883651/524288000 : ℝ) (722358469/655360000 : ℝ) (7921924593/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov411 hρ hρr (by linarith) hc

theorem cov409 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444701317/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577883651/524288000 : ℝ) with hb | hb
  · exact ival (1444701317/1310720000 : ℝ) (577883651/524288000 : ℝ) (3960970107/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov410 hρ hρr (by linarith) hc

theorem cov408 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889387013/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444701317/1310720000 : ℝ) with hb | hb
  · exact ival (2889387013/2621440000 : ℝ) (1444701317/1310720000 : ℝ) (1584391167/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov409 hρ hρr (by linarith) hc

theorem cov407 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11286607/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889387013/2621440000 : ℝ) with hb | hb
  · exact ival (11286607/10240000 : ℝ) (2889387013/2621440000 : ℝ) (30945201/10240000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov408 hρ hρr (by linarith) hc

theorem cov406 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889355771/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11286607/10240000 : ℝ) with hb | hb
  · exact ival (2889355771/2621440000 : ℝ) (11286607/10240000 : ℝ) (7921987077/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov407 hρ hρr (by linarith) hc

theorem cov405 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57786803/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889355771/2621440000 : ℝ) with hb | hb
  · exact ival (57786803/52428800 : ℝ) (2889355771/2621440000 : ℝ) (3961001349/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov406 hρ hρr (by linarith) hc

theorem cov404 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889324529/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57786803/52428800 : ℝ) with hb | hb
  · exact ival (2889324529/2621440000 : ℝ) (57786803/52428800 : ℝ) (7922018319/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov405 hρ hρr (by linarith) hc

theorem cov403 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722327227/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889324529/2621440000 : ℝ) with hb | hb
  · exact ival (722327227/655360000 : ℝ) (2889324529/2621440000 : ℝ) (396101697/131072000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov404 hρ hρr (by linarith) hc

theorem cov402 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889293287/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722327227/655360000 : ℝ) with hb | hb
  · exact ival (2889293287/2621440000 : ℝ) (722327227/655360000 : ℝ) (7922049561/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov403 hρ hρr (by linarith) hc

theorem cov401 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444638833/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889293287/2621440000 : ℝ) with hb | hb
  · exact ival (1444638833/1310720000 : ℝ) (2889293287/2621440000 : ℝ) (3961032591/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov402 hρ hρr (by linarith) hc

theorem cov400 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577852409/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444638833/1310720000 : ℝ) with hb | hb
  · exact ival (577852409/524288000 : ℝ) (1444638833/1310720000 : ℝ) (7922080803/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov401 hρ hρr (by linarith) hc

theorem cov399 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361155803/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577852409/524288000 : ℝ) with hb | hb
  · exact ival (361155803/327680000 : ℝ) (577852409/524288000 : ℝ) (990262053/327680000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov400 hρ hρr (by linarith) hc

theorem cov398 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889230803/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361155803/327680000 : ℝ) with hb | hb
  · exact ival (2889230803/2621440000 : ℝ) (361155803/327680000 : ℝ) (1584422409/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov399 hρ hρr (by linarith) hc

theorem cov397 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444607591/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889230803/2621440000 : ℝ) with hb | hb
  · exact ival (1444607591/1310720000 : ℝ) (2889230803/2621440000 : ℝ) (3961063833/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov398 hρ hρr (by linarith) hc

theorem cov396 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889199561/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444607591/1310720000 : ℝ) with hb | hb
  · exact ival (2889199561/2621440000 : ℝ) (1444607591/1310720000 : ℝ) (7922143287/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov397 hρ hρr (by linarith) hc

theorem cov395 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144459197/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889199561/2621440000 : ℝ) with hb | hb
  · exact ival (144459197/131072000 : ℝ) (2889199561/2621440000 : ℝ) (1980539727/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov396 hρ hρr (by linarith) hc

theorem cov394 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889168319/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144459197/131072000 : ℝ) with hb | hb
  · exact ival (2889168319/2621440000 : ℝ) (144459197/131072000 : ℝ) (7922174529/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov395 hρ hρr (by linarith) hc

theorem cov393 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444576349/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889168319/2621440000 : ℝ) with hb | hb
  · exact ival (1444576349/1310720000 : ℝ) (2889168319/2621440000 : ℝ) (158443803/52428800 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov394 hρ hρr (by linarith) hc

theorem cov392 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889137077/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444576349/1310720000 : ℝ) with hb | hb
  · exact ival (2889137077/2621440000 : ℝ) (1444576349/1310720000 : ℝ) (7922205771/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov393 hρ hρr (by linarith) hc

theorem cov391 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180570091/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889137077/2621440000 : ℝ) with hb | hb
  · exact ival (180570091/163840000 : ℝ) (2889137077/2621440000 : ℝ) (495138837/163840000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov392 hρ hρr (by linarith) hc

theorem cov390 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577821167/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180570091/163840000 : ℝ) with hb | hb
  · exact ival (577821167/524288000 : ℝ) (180570091/163840000 : ℝ) (7922237013/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov391 hρ hρr (by linarith) hc

theorem cov389 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444545107/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577821167/524288000 : ℝ) with hb | hb
  · exact ival (1444545107/1310720000 : ℝ) (577821167/524288000 : ℝ) (3961126317/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov390 hρ hρr (by linarith) hc

theorem cov388 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889074593/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444545107/1310720000 : ℝ) with hb | hb
  · exact ival (2889074593/2621440000 : ℝ) (1444545107/1310720000 : ℝ) (1584453651/524288000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov389 hρ hρr (by linarith) hc

theorem cov387 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722264743/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889074593/2621440000 : ℝ) with hb | hb
  · exact ival (722264743/655360000 : ℝ) (2889074593/2621440000 : ℝ) (1980570969/655360000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov388 hρ hρr (by linarith) hc

theorem cov386 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889043351/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722264743/655360000 : ℝ) with hb | hb
  · exact ival (2889043351/2621440000 : ℝ) (722264743/655360000 : ℝ) (7922299497/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov387 hρ hρr (by linarith) hc

theorem cov385 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288902773/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889043351/2621440000 : ℝ) with hb | hb
  · exact ival (288902773/262144000 : ℝ) (2889043351/2621440000 : ℝ) (3961157559/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov386 hρ hρr (by linarith) hc

theorem cov384 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2889012109/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288902773/262144000 : ℝ) with hb | hb
  · exact ival (2889012109/2621440000 : ℝ) (288902773/262144000 : ℝ) (7922330739/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov385 hρ hρr (by linarith) hc

theorem cov383 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361124561/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2889012109/2621440000 : ℝ) with hb | hb
  · exact ival (361124561/327680000 : ℝ) (2889012109/2621440000 : ℝ) (198058659/65536000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov384 hρ hρr (by linarith) hc

theorem cov382 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888980867/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361124561/327680000 : ℝ) with hb | hb
  · exact ival (2888980867/2621440000 : ℝ) (361124561/327680000 : ℝ) (7922361981/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov383 hρ hρr (by linarith) hc

theorem cov381 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444482623/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888980867/2621440000 : ℝ) with hb | hb
  · exact ival (1444482623/1310720000 : ℝ) (2888980867/2621440000 : ℝ) (3961188801/1310720000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov382 hρ hρr (by linarith) hc

theorem cov380 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23111597/20971520 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444482623/1310720000 : ℝ) with hb | hb
  · exact ival (23111597/20971520 : ℝ) (1444482623/1310720000 : ℝ) (7922393223/2621440000 : ℝ) (1129/1024 : ℝ) (1547/512 : ℝ) (488078793/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov381 hρ hρr (by linarith) hc

theorem cov379 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722233501/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23111597/20971520 : ℝ) with hb | hb
  · exact ival (722233501/655360000 : ℝ) (23111597/20971520 : ℝ) (1980602211/655360000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov380 hρ hρr (by linarith) hc

theorem cov378 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888918383/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722233501/655360000 : ℝ) with hb | hb
  · exact ival (2888918383/2621440000 : ℝ) (722233501/655360000 : ℝ) (1584484893/524288000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov379 hρ hρr (by linarith) hc

theorem cov377 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444451381/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888918383/2621440000 : ℝ) with hb | hb
  · exact ival (1444451381/1310720000 : ℝ) (2888918383/2621440000 : ℝ) (3961220043/1310720000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov378 hρ hρr (by linarith) hc

theorem cov376 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888887141/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444451381/1310720000 : ℝ) with hb | hb
  · exact ival (2888887141/2621440000 : ℝ) (1444451381/1310720000 : ℝ) (7922455707/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov377 hρ hρr (by linarith) hc

theorem cov375 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (18055447/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888887141/2621440000 : ℝ) with hb | hb
  · exact ival (18055447/16384000 : ℝ) (2888887141/2621440000 : ℝ) (247577229/81920000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov376 hρ hρr (by linarith) hc

theorem cov374 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888855899/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (18055447/16384000 : ℝ) with hb | hb
  · exact ival (2888855899/2621440000 : ℝ) (18055447/16384000 : ℝ) (7922486949/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov375 hρ hρr (by linarith) hc

theorem cov373 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444420139/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888855899/2621440000 : ℝ) with hb | hb
  · exact ival (1444420139/1310720000 : ℝ) (2888855899/2621440000 : ℝ) (792250257/262144000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov374 hρ hρr (by linarith) hc

theorem cov372 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888824657/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444420139/1310720000 : ℝ) with hb | hb
  · exact ival (2888824657/2621440000 : ℝ) (1444420139/1310720000 : ℝ) (7922518191/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov373 hρ hρr (by linarith) hc

theorem cov371 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722202259/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888824657/2621440000 : ℝ) with hb | hb
  · exact ival (722202259/655360000 : ℝ) (2888824657/2621440000 : ℝ) (1980633453/655360000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov372 hρ hρr (by linarith) hc

theorem cov370 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577758683/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722202259/655360000 : ℝ) with hb | hb
  · exact ival (577758683/524288000 : ℝ) (722202259/655360000 : ℝ) (7922549433/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov371 hρ hρr (by linarith) hc

theorem cov369 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444388897/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577758683/524288000 : ℝ) with hb | hb
  · exact ival (1444388897/1310720000 : ℝ) (577758683/524288000 : ℝ) (3961282527/1310720000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov370 hρ hρr (by linarith) hc

theorem cov368 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888762173/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444388897/1310720000 : ℝ) with hb | hb
  · exact ival (2888762173/2621440000 : ℝ) (1444388897/1310720000 : ℝ) (316903227/104857600 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov369 hρ hρr (by linarith) hc

theorem cov367 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361093319/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888762173/2621440000 : ℝ) with hb | hb
  · exact ival (361093319/327680000 : ℝ) (2888762173/2621440000 : ℝ) (990324537/327680000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov368 hρ hρr (by linarith) hc

theorem cov366 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888730931/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361093319/327680000 : ℝ) with hb | hb
  · exact ival (2888730931/2621440000 : ℝ) (361093319/327680000 : ℝ) (7922611917/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov367 hρ hρr (by linarith) hc

theorem cov365 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288871531/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888730931/2621440000 : ℝ) with hb | hb
  · exact ival (288871531/262144000 : ℝ) (2888730931/2621440000 : ℝ) (3961313769/1310720000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov366 hρ hρr (by linarith) hc

theorem cov364 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888699689/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288871531/262144000 : ℝ) with hb | hb
  · exact ival (2888699689/2621440000 : ℝ) (288871531/262144000 : ℝ) (7922643159/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov365 hρ hρr (by linarith) hc

theorem cov363 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722171017/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888699689/2621440000 : ℝ) with hb | hb
  · exact ival (722171017/655360000 : ℝ) (2888699689/2621440000 : ℝ) (396132939/131072000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov364 hρ hρr (by linarith) hc

theorem cov362 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888668447/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722171017/655360000 : ℝ) with hb | hb
  · exact ival (2888668447/2621440000 : ℝ) (722171017/655360000 : ℝ) (7922674401/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov363 hρ hρr (by linarith) hc

theorem cov361 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444326413/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888668447/2621440000 : ℝ) with hb | hb
  · exact ival (1444326413/1310720000 : ℝ) (2888668447/2621440000 : ℝ) (3961345011/1310720000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov362 hρ hρr (by linarith) hc

theorem cov360 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577727441/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444326413/1310720000 : ℝ) with hb | hb
  · exact ival (577727441/524288000 : ℝ) (1444326413/1310720000 : ℝ) (7922705643/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov361 hρ hρr (by linarith) hc

theorem cov359 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180538849/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577727441/524288000 : ℝ) with hb | hb
  · exact ival (180538849/163840000 : ℝ) (577727441/524288000 : ℝ) (495170079/163840000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov360 hρ hρr (by linarith) hc

theorem cov358 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888605963/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180538849/163840000 : ℝ) with hb | hb
  · exact ival (2888605963/2621440000 : ℝ) (180538849/163840000 : ℝ) (1584547377/524288000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov359 hρ hρr (by linarith) hc

theorem cov357 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444295171/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888605963/2621440000 : ℝ) with hb | hb
  · exact ival (1444295171/1310720000 : ℝ) (2888605963/2621440000 : ℝ) (3961376253/1310720000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov358 hρ hρr (by linarith) hc

theorem cov356 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888574721/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444295171/1310720000 : ℝ) with hb | hb
  · exact ival (2888574721/2621440000 : ℝ) (1444295171/1310720000 : ℝ) (7922768127/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov357 hρ hρr (by linarith) hc

theorem cov355 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28885591/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888574721/2621440000 : ℝ) with hb | hb
  · exact ival (28885591/26214400 : ℝ) (2888574721/2621440000 : ℝ) (1980695937/655360000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov356 hρ hρr (by linarith) hc

theorem cov354 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888543479/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28885591/26214400 : ℝ) with hb | hb
  · exact ival (2888543479/2621440000 : ℝ) (28885591/26214400 : ℝ) (7922799369/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov355 hρ hρr (by linarith) hc

theorem cov353 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444263929/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888543479/2621440000 : ℝ) with hb | hb
  · exact ival (1444263929/1310720000 : ℝ) (2888543479/2621440000 : ℝ) (792281499/262144000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov354 hρ hρr (by linarith) hc

theorem cov352 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888512237/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444263929/1310720000 : ℝ) with hb | hb
  · exact ival (2888512237/2621440000 : ℝ) (1444263929/1310720000 : ℝ) (7922830611/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov353 hρ hρr (by linarith) hc

theorem cov351 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (361062077/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888512237/2621440000 : ℝ) with hb | hb
  · exact ival (361062077/327680000 : ℝ) (2888512237/2621440000 : ℝ) (990355779/327680000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov352 hρ hρr (by linarith) hc

theorem cov350 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577696199/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (361062077/327680000 : ℝ) with hb | hb
  · exact ival (577696199/524288000 : ℝ) (361062077/327680000 : ℝ) (7922861853/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov351 hρ hρr (by linarith) hc

theorem cov349 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444232687/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577696199/524288000 : ℝ) with hb | hb
  · exact ival (1444232687/1310720000 : ℝ) (577696199/524288000 : ℝ) (3961438737/1310720000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov350 hρ hρr (by linarith) hc

theorem cov348 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888449753/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444232687/1310720000 : ℝ) with hb | hb
  · exact ival (2888449753/2621440000 : ℝ) (1444232687/1310720000 : ℝ) (1584578619/524288000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov349 hρ hρr (by linarith) hc

theorem cov347 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722108533/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888449753/2621440000 : ℝ) with hb | hb
  · exact ival (722108533/655360000 : ℝ) (2888449753/2621440000 : ℝ) (1980727179/655360000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov348 hρ hρr (by linarith) hc

theorem cov346 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888418511/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722108533/655360000 : ℝ) with hb | hb
  · exact ival (2888418511/2621440000 : ℝ) (722108533/655360000 : ℝ) (7922924337/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov347 hρ hρr (by linarith) hc

theorem cov345 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288840289/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888418511/2621440000 : ℝ) with hb | hb
  · exact ival (288840289/262144000 : ℝ) (2888418511/2621440000 : ℝ) (3961469979/1310720000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov346 hρ hρr (by linarith) hc

theorem cov344 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888387269/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288840289/262144000 : ℝ) with hb | hb
  · exact ival (2888387269/2621440000 : ℝ) (288840289/262144000 : ℝ) (7922955579/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov345 hρ hρr (by linarith) hc

theorem cov343 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45130807/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888387269/2621440000 : ℝ) with hb | hb
  · exact ival (45130807/40960000 : ℝ) (2888387269/2621440000 : ℝ) (4951857/1638400 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov344 hρ hρr (by linarith) hc

theorem cov342 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888356027/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45130807/40960000 : ℝ) with hb | hb
  · exact ival (2888356027/2621440000 : ℝ) (45130807/40960000 : ℝ) (7922986821/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov343 hρ hρr (by linarith) hc

theorem cov341 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444170203/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888356027/2621440000 : ℝ) with hb | hb
  · exact ival (1444170203/1310720000 : ℝ) (2888356027/2621440000 : ℝ) (3961501221/1310720000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov342 hρ hρr (by linarith) hc

theorem cov340 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577664957/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444170203/1310720000 : ℝ) with hb | hb
  · exact ival (577664957/524288000 : ℝ) (1444170203/1310720000 : ℝ) (7923018063/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov341 hρ hρr (by linarith) hc

theorem cov339 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722077291/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577664957/524288000 : ℝ) with hb | hb
  · exact ival (722077291/655360000 : ℝ) (577664957/524288000 : ℝ) (1980758421/655360000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov340 hρ hρr (by linarith) hc

theorem cov338 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888293543/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722077291/655360000 : ℝ) with hb | hb
  · exact ival (2888293543/2621440000 : ℝ) (722077291/655360000 : ℝ) (1584609861/524288000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov339 hρ hρr (by linarith) hc

theorem cov337 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444138961/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888293543/2621440000 : ℝ) with hb | hb
  · exact ival (1444138961/1310720000 : ℝ) (2888293543/2621440000 : ℝ) (3961532463/1310720000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov338 hρ hρr (by linarith) hc

theorem cov336 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888262301/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444138961/1310720000 : ℝ) with hb | hb
  · exact ival (2888262301/2621440000 : ℝ) (1444138961/1310720000 : ℝ) (7923080547/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov337 hρ hρr (by linarith) hc

theorem cov335 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72206167/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888262301/2621440000 : ℝ) with hb | hb
  · exact ival (72206167/65536000 : ℝ) (2888262301/2621440000 : ℝ) (990387021/327680000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov336 hρ hρr (by linarith) hc

theorem cov334 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888231059/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72206167/65536000 : ℝ) with hb | hb
  · exact ival (2888231059/2621440000 : ℝ) (72206167/65536000 : ℝ) (7923111789/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov335 hρ hρr (by linarith) hc

theorem cov333 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444107719/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888231059/2621440000 : ℝ) with hb | hb
  · exact ival (1444107719/1310720000 : ℝ) (2888231059/2621440000 : ℝ) (792312741/262144000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov334 hρ hρr (by linarith) hc

theorem cov332 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888199817/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444107719/1310720000 : ℝ) with hb | hb
  · exact ival (2888199817/2621440000 : ℝ) (1444107719/1310720000 : ℝ) (7923143031/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov333 hρ hρr (by linarith) hc

theorem cov331 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722046049/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888199817/2621440000 : ℝ) with hb | hb
  · exact ival (722046049/655360000 : ℝ) (2888199817/2621440000 : ℝ) (1980789663/655360000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov332 hρ hρr (by linarith) hc

theorem cov330 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115526743/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722046049/655360000 : ℝ) with hb | hb
  · exact ival (115526743/104857600 : ℝ) (722046049/655360000 : ℝ) (7923174273/2621440000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov331 hρ hρr (by linarith) hc

theorem cov329 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444076477/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115526743/104857600 : ℝ) with hb | hb
  · exact ival (1444076477/1310720000 : ℝ) (115526743/104857600 : ℝ) (3961594947/1310720000 : ℝ) (141/128 : ℝ) (1547/512 : ℝ) (483648133/5000000000 : ℝ) (11057482249/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov330 hρ hρr (by linarith) hc

theorem cov328 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888137333/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444076477/1310720000 : ℝ) with hb | hb
  · exact ival (2888137333/2621440000 : ℝ) (1444076477/1310720000 : ℝ) (1584641103/524288000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov329 hρ hρr (by linarith) hc

theorem cov327 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180507607/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888137333/2621440000 : ℝ) with hb | hb
  · exact ival (180507607/163840000 : ℝ) (2888137333/2621440000 : ℝ) (495201321/163840000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov328 hρ hρr (by linarith) hc

theorem cov326 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888106091/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180507607/163840000 : ℝ) with hb | hb
  · exact ival (2888106091/2621440000 : ℝ) (180507607/163840000 : ℝ) (7923236757/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov327 hρ hρr (by linarith) hc

theorem cov325 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288809047/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888106091/2621440000 : ℝ) with hb | hb
  · exact ival (288809047/262144000 : ℝ) (2888106091/2621440000 : ℝ) (3961626189/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov326 hρ hρr (by linarith) hc

theorem cov324 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888074849/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288809047/262144000 : ℝ) with hb | hb
  · exact ival (2888074849/2621440000 : ℝ) (288809047/262144000 : ℝ) (7923267999/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov325 hρ hρr (by linarith) hc

theorem cov323 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (722014807/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888074849/2621440000 : ℝ) with hb | hb
  · exact ival (722014807/655360000 : ℝ) (2888074849/2621440000 : ℝ) (396164181/131072000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov324 hρ hρr (by linarith) hc

theorem cov322 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2888043607/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (722014807/655360000 : ℝ) with hb | hb
  · exact ival (2888043607/2621440000 : ℝ) (722014807/655360000 : ℝ) (7923299241/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov323 hρ hρr (by linarith) hc

theorem cov321 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1444013993/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2888043607/2621440000 : ℝ) with hb | hb
  · exact ival (1444013993/1310720000 : ℝ) (2888043607/2621440000 : ℝ) (3961657431/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov322 hρ hρr (by linarith) hc

theorem cov320 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577602473/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1444013993/1310720000 : ℝ) with hb | hb
  · exact ival (577602473/524288000 : ℝ) (1444013993/1310720000 : ℝ) (7923330483/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov321 hρ hρr (by linarith) hc

theorem cov319 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360999593/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577602473/524288000 : ℝ) with hb | hb
  · exact ival (360999593/327680000 : ℝ) (577602473/524288000 : ℝ) (990418263/327680000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov320 hρ hρr (by linarith) hc

theorem cov318 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887981123/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360999593/327680000 : ℝ) with hb | hb
  · exact ival (2887981123/2621440000 : ℝ) (360999593/327680000 : ℝ) (316934469/104857600 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov319 hρ hρr (by linarith) hc

theorem cov317 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443982751/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887981123/2621440000 : ℝ) with hb | hb
  · exact ival (1443982751/1310720000 : ℝ) (2887981123/2621440000 : ℝ) (3961688673/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov318 hρ hρr (by linarith) hc

theorem cov316 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887949881/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443982751/1310720000 : ℝ) with hb | hb
  · exact ival (2887949881/2621440000 : ℝ) (1443982751/1310720000 : ℝ) (7923392967/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov317 hρ hρr (by linarith) hc

theorem cov315 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144396713/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887949881/2621440000 : ℝ) with hb | hb
  · exact ival (144396713/131072000 : ℝ) (2887949881/2621440000 : ℝ) (1980852147/655360000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov316 hρ hρr (by linarith) hc

theorem cov314 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887918639/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144396713/131072000 : ℝ) with hb | hb
  · exact ival (2887918639/2621440000 : ℝ) (144396713/131072000 : ℝ) (7923424209/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov315 hρ hρr (by linarith) hc

theorem cov313 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443951509/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887918639/2621440000 : ℝ) with hb | hb
  · exact ival (1443951509/1310720000 : ℝ) (2887918639/2621440000 : ℝ) (792343983/262144000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov314 hρ hρr (by linarith) hc

theorem cov312 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887887397/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443951509/1310720000 : ℝ) with hb | hb
  · exact ival (2887887397/2621440000 : ℝ) (1443951509/1310720000 : ℝ) (7923455451/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov313 hρ hρr (by linarith) hc

theorem cov311 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90245993/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887887397/2621440000 : ℝ) with hb | hb
  · exact ival (90245993/81920000 : ℝ) (2887887397/2621440000 : ℝ) (247608471/81920000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov312 hρ hρr (by linarith) hc

theorem cov310 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577571231/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90245993/81920000 : ℝ) with hb | hb
  · exact ival (577571231/524288000 : ℝ) (90245993/81920000 : ℝ) (7923486693/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov311 hρ hρr (by linarith) hc

theorem cov309 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443920267/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577571231/524288000 : ℝ) with hb | hb
  · exact ival (1443920267/1310720000 : ℝ) (577571231/524288000 : ℝ) (3961751157/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov310 hρ hρr (by linarith) hc

theorem cov308 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887824913/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443920267/1310720000 : ℝ) with hb | hb
  · exact ival (2887824913/2621440000 : ℝ) (1443920267/1310720000 : ℝ) (1584703587/524288000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov309 hρ hρr (by linarith) hc

theorem cov307 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721952323/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887824913/2621440000 : ℝ) with hb | hb
  · exact ival (721952323/655360000 : ℝ) (2887824913/2621440000 : ℝ) (1980883389/655360000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov308 hρ hρr (by linarith) hc

theorem cov306 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887793671/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721952323/655360000 : ℝ) with hb | hb
  · exact ival (2887793671/2621440000 : ℝ) (721952323/655360000 : ℝ) (7923549177/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov307 hρ hρr (by linarith) hc

theorem cov305 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57755561/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887793671/2621440000 : ℝ) with hb | hb
  · exact ival (57755561/52428800 : ℝ) (2887793671/2621440000 : ℝ) (3961782399/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov306 hρ hρr (by linarith) hc

theorem cov304 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887762429/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57755561/52428800 : ℝ) with hb | hb
  · exact ival (2887762429/2621440000 : ℝ) (57755561/52428800 : ℝ) (7923580419/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov305 hρ hρr (by linarith) hc

theorem cov303 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360968351/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887762429/2621440000 : ℝ) with hb | hb
  · exact ival (360968351/327680000 : ℝ) (2887762429/2621440000 : ℝ) (198089901/65536000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov304 hρ hρr (by linarith) hc

theorem cov302 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887731187/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360968351/327680000 : ℝ) with hb | hb
  · exact ival (2887731187/2621440000 : ℝ) (360968351/327680000 : ℝ) (7923611661/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov303 hρ hρr (by linarith) hc

theorem cov301 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443857783/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887731187/2621440000 : ℝ) with hb | hb
  · exact ival (1443857783/1310720000 : ℝ) (2887731187/2621440000 : ℝ) (3961813641/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov302 hρ hρr (by linarith) hc

theorem cov300 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577539989/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443857783/1310720000 : ℝ) with hb | hb
  · exact ival (577539989/524288000 : ℝ) (1443857783/1310720000 : ℝ) (7923642903/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov301 hρ hρr (by linarith) hc

theorem cov299 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721921081/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577539989/524288000 : ℝ) with hb | hb
  · exact ival (721921081/655360000 : ℝ) (577539989/524288000 : ℝ) (1980914631/655360000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov300 hρ hρr (by linarith) hc

theorem cov298 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887668703/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721921081/655360000 : ℝ) with hb | hb
  · exact ival (2887668703/2621440000 : ℝ) (721921081/655360000 : ℝ) (1584734829/524288000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov299 hρ hρr (by linarith) hc

theorem cov297 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443826541/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887668703/2621440000 : ℝ) with hb | hb
  · exact ival (1443826541/1310720000 : ℝ) (2887668703/2621440000 : ℝ) (3961844883/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov298 hρ hρr (by linarith) hc

theorem cov296 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887637461/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443826541/1310720000 : ℝ) with hb | hb
  · exact ival (2887637461/2621440000 : ℝ) (1443826541/1310720000 : ℝ) (7923705387/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov297 hρ hρr (by linarith) hc

theorem cov295 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36095273/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887637461/2621440000 : ℝ) with hb | hb
  · exact ival (36095273/32768000 : ℝ) (2887637461/2621440000 : ℝ) (495232563/163840000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov296 hρ hρr (by linarith) hc

theorem cov294 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887606219/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36095273/32768000 : ℝ) with hb | hb
  · exact ival (2887606219/2621440000 : ℝ) (36095273/32768000 : ℝ) (7923736629/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov295 hρ hρr (by linarith) hc

theorem cov293 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443795299/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887606219/2621440000 : ℝ) with hb | hb
  · exact ival (1443795299/1310720000 : ℝ) (2887606219/2621440000 : ℝ) (31695009/10485760 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov294 hρ hρr (by linarith) hc

theorem cov292 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887574977/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443795299/1310720000 : ℝ) with hb | hb
  · exact ival (2887574977/2621440000 : ℝ) (1443795299/1310720000 : ℝ) (7923767871/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov293 hρ hρr (by linarith) hc

theorem cov291 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721889839/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887574977/2621440000 : ℝ) with hb | hb
  · exact ival (721889839/655360000 : ℝ) (2887574977/2621440000 : ℝ) (1980945873/655360000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov292 hρ hρr (by linarith) hc

theorem cov290 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577508747/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721889839/655360000 : ℝ) with hb | hb
  · exact ival (577508747/524288000 : ℝ) (721889839/655360000 : ℝ) (7923799113/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov291 hρ hρr (by linarith) hc

theorem cov289 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443764057/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577508747/524288000 : ℝ) with hb | hb
  · exact ival (1443764057/1310720000 : ℝ) (577508747/524288000 : ℝ) (3961907367/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov290 hρ hρr (by linarith) hc

theorem cov288 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887512493/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443764057/1310720000 : ℝ) with hb | hb
  · exact ival (2887512493/2621440000 : ℝ) (1443764057/1310720000 : ℝ) (1584766071/524288000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov289 hρ hρr (by linarith) hc

theorem cov287 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360937109/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887512493/2621440000 : ℝ) with hb | hb
  · exact ival (360937109/327680000 : ℝ) (2887512493/2621440000 : ℝ) (990480747/327680000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov288 hρ hρr (by linarith) hc

theorem cov286 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887481251/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360937109/327680000 : ℝ) with hb | hb
  · exact ival (2887481251/2621440000 : ℝ) (360937109/327680000 : ℝ) (7923861597/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov287 hρ hρr (by linarith) hc

theorem cov285 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288746563/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887481251/2621440000 : ℝ) with hb | hb
  · exact ival (288746563/262144000 : ℝ) (2887481251/2621440000 : ℝ) (3961938609/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov286 hρ hρr (by linarith) hc

theorem cov284 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887450009/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288746563/262144000 : ℝ) with hb | hb
  · exact ival (2887450009/2621440000 : ℝ) (288746563/262144000 : ℝ) (7923892839/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov285 hρ hρr (by linarith) hc

theorem cov283 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721858597/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887450009/2621440000 : ℝ) with hb | hb
  · exact ival (721858597/655360000 : ℝ) (2887450009/2621440000 : ℝ) (396195423/131072000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov284 hρ hρr (by linarith) hc

theorem cov282 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887418767/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721858597/655360000 : ℝ) with hb | hb
  · exact ival (2887418767/2621440000 : ℝ) (721858597/655360000 : ℝ) (7923924081/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov283 hρ hρr (by linarith) hc

theorem cov281 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443701573/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887418767/2621440000 : ℝ) with hb | hb
  · exact ival (1443701573/1310720000 : ℝ) (2887418767/2621440000 : ℝ) (3961969851/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov282 hρ hρr (by linarith) hc

theorem cov280 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115495501/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443701573/1310720000 : ℝ) with hb | hb
  · exact ival (115495501/104857600 : ℝ) (1443701573/1310720000 : ℝ) (7923955323/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov281 hρ hρr (by linarith) hc

theorem cov279 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22557593/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115495501/104857600 : ℝ) with hb | hb
  · exact ival (22557593/20480000 : ℝ) (115495501/104857600 : ℝ) (61906023/20480000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov280 hρ hρr (by linarith) hc

theorem cov278 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887356283/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22557593/20480000 : ℝ) with hb | hb
  · exact ival (2887356283/2621440000 : ℝ) (22557593/20480000 : ℝ) (1584797313/524288000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov279 hρ hρr (by linarith) hc

theorem cov277 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443670331/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887356283/2621440000 : ℝ) with hb | hb
  · exact ival (1443670331/1310720000 : ℝ) (2887356283/2621440000 : ℝ) (3962001093/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov278 hρ hρr (by linarith) hc

theorem cov276 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887325041/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443670331/1310720000 : ℝ) with hb | hb
  · exact ival (2887325041/2621440000 : ℝ) (1443670331/1310720000 : ℝ) (7924017807/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov277 hρ hρr (by linarith) hc

theorem cov275 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144365471/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887325041/2621440000 : ℝ) with hb | hb
  · exact ival (144365471/131072000 : ℝ) (2887325041/2621440000 : ℝ) (1981008357/655360000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov276 hρ hρr (by linarith) hc

theorem cov274 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887293799/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144365471/131072000 : ℝ) with hb | hb
  · exact ival (2887293799/2621440000 : ℝ) (144365471/131072000 : ℝ) (7924049049/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov275 hρ hρr (by linarith) hc

theorem cov273 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443639089/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887293799/2621440000 : ℝ) with hb | hb
  · exact ival (1443639089/1310720000 : ℝ) (2887293799/2621440000 : ℝ) (792406467/262144000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov274 hρ hρr (by linarith) hc

theorem cov272 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887262557/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443639089/1310720000 : ℝ) with hb | hb
  · exact ival (2887262557/2621440000 : ℝ) (1443639089/1310720000 : ℝ) (7924080291/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov273 hρ hρr (by linarith) hc

theorem cov271 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360905867/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887262557/2621440000 : ℝ) with hb | hb
  · exact ival (360905867/327680000 : ℝ) (2887262557/2621440000 : ℝ) (990511989/327680000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov272 hρ hρr (by linarith) hc

theorem cov270 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577446263/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360905867/327680000 : ℝ) with hb | hb
  · exact ival (577446263/524288000 : ℝ) (360905867/327680000 : ℝ) (7924111533/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov271 hρ hρr (by linarith) hc

theorem cov269 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443607847/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577446263/524288000 : ℝ) with hb | hb
  · exact ival (1443607847/1310720000 : ℝ) (577446263/524288000 : ℝ) (3962063577/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov270 hρ hρr (by linarith) hc

theorem cov268 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887200073/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443607847/1310720000 : ℝ) with hb | hb
  · exact ival (2887200073/2621440000 : ℝ) (1443607847/1310720000 : ℝ) (316965711/104857600 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov269 hρ hρr (by linarith) hc

theorem cov267 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721796113/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887200073/2621440000 : ℝ) with hb | hb
  · exact ival (721796113/655360000 : ℝ) (2887200073/2621440000 : ℝ) (1981039599/655360000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov268 hρ hρr (by linarith) hc

theorem cov266 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887168831/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721796113/655360000 : ℝ) with hb | hb
  · exact ival (2887168831/2621440000 : ℝ) (721796113/655360000 : ℝ) (7924174017/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov267 hρ hρr (by linarith) hc

theorem cov265 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288715321/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887168831/2621440000 : ℝ) with hb | hb
  · exact ival (288715321/262144000 : ℝ) (2887168831/2621440000 : ℝ) (3962094819/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov266 hρ hρr (by linarith) hc

theorem cov264 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887137589/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288715321/262144000 : ℝ) with hb | hb
  · exact ival (2887137589/2621440000 : ℝ) (288715321/262144000 : ℝ) (7924205259/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov265 hρ hρr (by linarith) hc

theorem cov263 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180445123/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887137589/2621440000 : ℝ) with hb | hb
  · exact ival (180445123/163840000 : ℝ) (2887137589/2621440000 : ℝ) (99052761/32768000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov264 hρ hρr (by linarith) hc

theorem cov262 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887106347/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180445123/163840000 : ℝ) with hb | hb
  · exact ival (2887106347/2621440000 : ℝ) (180445123/163840000 : ℝ) (7924236501/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov263 hρ hρr (by linarith) hc

theorem cov261 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443545363/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887106347/2621440000 : ℝ) with hb | hb
  · exact ival (1443545363/1310720000 : ℝ) (2887106347/2621440000 : ℝ) (3962126061/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov262 hρ hρr (by linarith) hc

theorem cov260 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577415021/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443545363/1310720000 : ℝ) with hb | hb
  · exact ival (577415021/524288000 : ℝ) (1443545363/1310720000 : ℝ) (7924267743/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov261 hρ hρr (by linarith) hc

theorem cov259 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721764871/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577415021/524288000 : ℝ) with hb | hb
  · exact ival (721764871/655360000 : ℝ) (577415021/524288000 : ℝ) (1981070841/655360000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov260 hρ hρr (by linarith) hc

theorem cov258 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887043863/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721764871/655360000 : ℝ) with hb | hb
  · exact ival (2887043863/2621440000 : ℝ) (721764871/655360000 : ℝ) (1584859797/524288000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov259 hρ hρr (by linarith) hc

theorem cov257 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443514121/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887043863/2621440000 : ℝ) with hb | hb
  · exact ival (1443514121/1310720000 : ℝ) (2887043863/2621440000 : ℝ) (3962157303/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov258 hρ hρr (by linarith) hc

theorem cov256 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2887012621/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443514121/1310720000 : ℝ) with hb | hb
  · exact ival (2887012621/2621440000 : ℝ) (1443514121/1310720000 : ℝ) (7924330227/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov257 hρ hρr (by linarith) hc

theorem cov255 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886997/2621440 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2887012621/2621440000 : ℝ) with hb | hb
  · exact ival (2886997/2621440 : ℝ) (2887012621/2621440000 : ℝ) (990543231/327680000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov256 hρ hρr (by linarith) hc

theorem cov254 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886981379/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886997/2621440 : ℝ) with hb | hb
  · exact ival (2886981379/2621440000 : ℝ) (2886997/2621440 : ℝ) (7924361469/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov255 hρ hρr (by linarith) hc

theorem cov253 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443482879/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886981379/2621440000 : ℝ) with hb | hb
  · exact ival (1443482879/1310720000 : ℝ) (2886981379/2621440000 : ℝ) (792437709/262144000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov254 hρ hρr (by linarith) hc

theorem cov252 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886950137/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443482879/1310720000 : ℝ) with hb | hb
  · exact ival (2886950137/2621440000 : ℝ) (1443482879/1310720000 : ℝ) (7924392711/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov253 hρ hρr (by linarith) hc

theorem cov251 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721733629/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886950137/2621440000 : ℝ) with hb | hb
  · exact ival (721733629/655360000 : ℝ) (2886950137/2621440000 : ℝ) (1981102083/655360000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov252 hρ hρr (by linarith) hc

theorem cov250 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577383779/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721733629/655360000 : ℝ) with hb | hb
  · exact ival (577383779/524288000 : ℝ) (721733629/655360000 : ℝ) (7924423953/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov251 hρ hρr (by linarith) hc

theorem cov249 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443451637/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577383779/524288000 : ℝ) with hb | hb
  · exact ival (1443451637/1310720000 : ℝ) (577383779/524288000 : ℝ) (3962219787/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov250 hρ hρr (by linarith) hc

theorem cov248 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886887653/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443451637/1310720000 : ℝ) with hb | hb
  · exact ival (2886887653/2621440000 : ℝ) (1443451637/1310720000 : ℝ) (1584891039/524288000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov249 hρ hρr (by linarith) hc

theorem cov247 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90214751/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886887653/2621440000 : ℝ) with hb | hb
  · exact ival (90214751/81920000 : ℝ) (2886887653/2621440000 : ℝ) (247639713/81920000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov248 hρ hρr (by linarith) hc

theorem cov246 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886856411/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90214751/81920000 : ℝ) with hb | hb
  · exact ival (2886856411/2621440000 : ℝ) (90214751/81920000 : ℝ) (7924486437/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov247 hρ hρr (by linarith) hc

theorem cov245 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288684079/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886856411/2621440000 : ℝ) with hb | hb
  · exact ival (288684079/262144000 : ℝ) (2886856411/2621440000 : ℝ) (3962251029/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov246 hρ hρr (by linarith) hc

theorem cov244 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886825169/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288684079/262144000 : ℝ) with hb | hb
  · exact ival (2886825169/2621440000 : ℝ) (288684079/262144000 : ℝ) (7924517679/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov245 hρ hρr (by linarith) hc

theorem cov243 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721702387/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886825169/2621440000 : ℝ) with hb | hb
  · exact ival (721702387/655360000 : ℝ) (2886825169/2621440000 : ℝ) (79245333/26214400 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov244 hρ hρr (by linarith) hc

theorem cov242 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886793927/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721702387/655360000 : ℝ) with hb | hb
  · exact ival (2886793927/2621440000 : ℝ) (721702387/655360000 : ℝ) (7924548921/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov243 hρ hρr (by linarith) hc

theorem cov241 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443389153/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886793927/2621440000 : ℝ) with hb | hb
  · exact ival (1443389153/1310720000 : ℝ) (2886793927/2621440000 : ℝ) (3962282271/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov242 hρ hρr (by linarith) hc

theorem cov240 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577352537/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443389153/1310720000 : ℝ) with hb | hb
  · exact ival (577352537/524288000 : ℝ) (1443389153/1310720000 : ℝ) (7924580163/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov241 hρ hρr (by linarith) hc

theorem cov239 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360843383/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577352537/524288000 : ℝ) with hb | hb
  · exact ival (360843383/327680000 : ℝ) (577352537/524288000 : ℝ) (990574473/327680000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov240 hρ hρr (by linarith) hc

theorem cov238 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886731443/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360843383/327680000 : ℝ) with hb | hb
  · exact ival (2886731443/2621440000 : ℝ) (360843383/327680000 : ℝ) (1584922281/524288000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov239 hρ hρr (by linarith) hc

theorem cov237 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443357911/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886731443/2621440000 : ℝ) with hb | hb
  · exact ival (1443357911/1310720000 : ℝ) (2886731443/2621440000 : ℝ) (3962313513/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov238 hρ hρr (by linarith) hc

theorem cov236 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886700201/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443357911/1310720000 : ℝ) with hb | hb
  · exact ival (2886700201/2621440000 : ℝ) (1443357911/1310720000 : ℝ) (7924642647/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov237 hρ hρr (by linarith) hc

theorem cov235 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144334229/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886700201/2621440000 : ℝ) with hb | hb
  · exact ival (144334229/131072000 : ℝ) (2886700201/2621440000 : ℝ) (1981164567/655360000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov236 hρ hρr (by linarith) hc

theorem cov234 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886668959/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144334229/131072000 : ℝ) with hb | hb
  · exact ival (2886668959/2621440000 : ℝ) (144334229/131072000 : ℝ) (7924673889/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov235 hρ hρr (by linarith) hc

theorem cov233 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443326669/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886668959/2621440000 : ℝ) with hb | hb
  · exact ival (1443326669/1310720000 : ℝ) (2886668959/2621440000 : ℝ) (792468951/262144000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov234 hρ hρr (by linarith) hc

theorem cov232 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886637717/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443326669/1310720000 : ℝ) with hb | hb
  · exact ival (2886637717/2621440000 : ℝ) (1443326669/1310720000 : ℝ) (7924705131/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov233 hρ hρr (by linarith) hc

theorem cov231 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180413881/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886637717/2621440000 : ℝ) with hb | hb
  · exact ival (180413881/163840000 : ℝ) (2886637717/2621440000 : ℝ) (495295047/163840000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov232 hρ hρr (by linarith) hc

theorem cov230 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115464259/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180413881/163840000 : ℝ) with hb | hb
  · exact ival (115464259/104857600 : ℝ) (180413881/163840000 : ℝ) (7924736373/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov231 hρ hρr (by linarith) hc

theorem cov229 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443295427/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115464259/104857600 : ℝ) with hb | hb
  · exact ival (1443295427/1310720000 : ℝ) (115464259/104857600 : ℝ) (3962375997/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov230 hρ hρr (by linarith) hc

theorem cov228 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886575233/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443295427/1310720000 : ℝ) with hb | hb
  · exact ival (2886575233/2621440000 : ℝ) (1443295427/1310720000 : ℝ) (1584953523/524288000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov229 hρ hρr (by linarith) hc

theorem cov227 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721639903/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886575233/2621440000 : ℝ) with hb | hb
  · exact ival (721639903/655360000 : ℝ) (2886575233/2621440000 : ℝ) (1981195809/655360000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov228 hρ hρr (by linarith) hc

theorem cov226 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886543991/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721639903/655360000 : ℝ) with hb | hb
  · exact ival (2886543991/2621440000 : ℝ) (721639903/655360000 : ℝ) (7924798857/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov227 hρ hρr (by linarith) hc

theorem cov225 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288652837/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886543991/2621440000 : ℝ) with hb | hb
  · exact ival (288652837/262144000 : ℝ) (2886543991/2621440000 : ℝ) (3962407239/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov226 hρ hρr (by linarith) hc

theorem cov224 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886512749/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288652837/262144000 : ℝ) with hb | hb
  · exact ival (2886512749/2621440000 : ℝ) (288652837/262144000 : ℝ) (7924830099/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov225 hρ hρr (by linarith) hc

theorem cov223 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360812141/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886512749/2621440000 : ℝ) with hb | hb
  · exact ival (360812141/327680000 : ℝ) (2886512749/2621440000 : ℝ) (198121143/65536000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov224 hρ hρr (by linarith) hc

theorem cov222 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886481507/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360812141/327680000 : ℝ) with hb | hb
  · exact ival (2886481507/2621440000 : ℝ) (360812141/327680000 : ℝ) (7924861341/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov223 hρ hρr (by linarith) hc

theorem cov221 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443232943/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886481507/2621440000 : ℝ) with hb | hb
  · exact ival (1443232943/1310720000 : ℝ) (2886481507/2621440000 : ℝ) (3962438481/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov222 hρ hρr (by linarith) hc

theorem cov220 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577290053/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443232943/1310720000 : ℝ) with hb | hb
  · exact ival (577290053/524288000 : ℝ) (1443232943/1310720000 : ℝ) (7924892583/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov221 hρ hρr (by linarith) hc

theorem cov219 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721608661/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577290053/524288000 : ℝ) with hb | hb
  · exact ival (721608661/655360000 : ℝ) (577290053/524288000 : ℝ) (1981227051/655360000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov220 hρ hρr (by linarith) hc

theorem cov218 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886419023/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721608661/655360000 : ℝ) with hb | hb
  · exact ival (2886419023/2621440000 : ℝ) (721608661/655360000 : ℝ) (316996953/104857600 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov219 hρ hρr (by linarith) hc

theorem cov217 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443201701/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886419023/2621440000 : ℝ) with hb | hb
  · exact ival (1443201701/1310720000 : ℝ) (2886419023/2621440000 : ℝ) (3962469723/1310720000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov218 hρ hρr (by linarith) hc

theorem cov216 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886387781/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443201701/1310720000 : ℝ) with hb | hb
  · exact ival (2886387781/2621440000 : ℝ) (1443201701/1310720000 : ℝ) (7924955067/2621440000 : ℝ) (141/128 : ℝ) (387/128 : ℝ) (483648133/5000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov217 hρ hρr (by linarith) hc

theorem cov215 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (9019913/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886387781/2621440000 : ℝ) with hb | hb
  · exact ival (9019913/8192000 : ℝ) (2886387781/2621440000 : ℝ) (123827667/40960000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov216 hρ hρr (by linarith) hc

theorem cov214 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886356539/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (9019913/8192000 : ℝ) with hb | hb
  · exact ival (2886356539/2621440000 : ℝ) (9019913/8192000 : ℝ) (7924986309/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov215 hρ hρr (by linarith) hc

theorem cov213 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443170459/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886356539/2621440000 : ℝ) with hb | hb
  · exact ival (1443170459/1310720000 : ℝ) (2886356539/2621440000 : ℝ) (792500193/262144000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov214 hρ hρr (by linarith) hc

theorem cov212 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886325297/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443170459/1310720000 : ℝ) with hb | hb
  · exact ival (2886325297/2621440000 : ℝ) (1443170459/1310720000 : ℝ) (7925017551/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov213 hρ hρr (by linarith) hc

theorem cov211 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721577419/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886325297/2621440000 : ℝ) with hb | hb
  · exact ival (721577419/655360000 : ℝ) (2886325297/2621440000 : ℝ) (1981258293/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov212 hρ hρr (by linarith) hc

theorem cov210 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577258811/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721577419/655360000 : ℝ) with hb | hb
  · exact ival (577258811/524288000 : ℝ) (721577419/655360000 : ℝ) (7925048793/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov211 hρ hρr (by linarith) hc

theorem cov209 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443139217/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577258811/524288000 : ℝ) with hb | hb
  · exact ival (1443139217/1310720000 : ℝ) (577258811/524288000 : ℝ) (3962532207/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov210 hρ hρr (by linarith) hc

theorem cov208 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886262813/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443139217/1310720000 : ℝ) with hb | hb
  · exact ival (2886262813/2621440000 : ℝ) (1443139217/1310720000 : ℝ) (1585016007/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov209 hρ hρr (by linarith) hc

theorem cov207 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360780899/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886262813/2621440000 : ℝ) with hb | hb
  · exact ival (360780899/327680000 : ℝ) (2886262813/2621440000 : ℝ) (990636957/327680000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov208 hρ hρr (by linarith) hc

theorem cov206 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886231571/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360780899/327680000 : ℝ) with hb | hb
  · exact ival (2886231571/2621440000 : ℝ) (360780899/327680000 : ℝ) (7925111277/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov207 hρ hρr (by linarith) hc

theorem cov205 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57724319/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886231571/2621440000 : ℝ) with hb | hb
  · exact ival (57724319/52428800 : ℝ) (2886231571/2621440000 : ℝ) (3962563449/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov206 hρ hρr (by linarith) hc

theorem cov204 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886200329/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57724319/52428800 : ℝ) with hb | hb
  · exact ival (2886200329/2621440000 : ℝ) (57724319/52428800 : ℝ) (7925142519/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov205 hρ hρr (by linarith) hc

theorem cov203 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721546177/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886200329/2621440000 : ℝ) with hb | hb
  · exact ival (721546177/655360000 : ℝ) (2886200329/2621440000 : ℝ) (396257907/131072000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov204 hρ hρr (by linarith) hc

theorem cov202 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886169087/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721546177/655360000 : ℝ) with hb | hb
  · exact ival (2886169087/2621440000 : ℝ) (721546177/655360000 : ℝ) (7925173761/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov203 hρ hρr (by linarith) hc

theorem cov201 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443076733/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886169087/2621440000 : ℝ) with hb | hb
  · exact ival (1443076733/1310720000 : ℝ) (2886169087/2621440000 : ℝ) (3962594691/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov202 hρ hρr (by linarith) hc

theorem cov200 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577227569/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443076733/1310720000 : ℝ) with hb | hb
  · exact ival (577227569/524288000 : ℝ) (1443076733/1310720000 : ℝ) (7925205003/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov201 hρ hρr (by linarith) hc

theorem cov199 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180382639/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577227569/524288000 : ℝ) with hb | hb
  · exact ival (180382639/163840000 : ℝ) (577227569/524288000 : ℝ) (495326289/163840000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov200 hρ hρr (by linarith) hc

theorem cov198 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886106603/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180382639/163840000 : ℝ) with hb | hb
  · exact ival (2886106603/2621440000 : ℝ) (180382639/163840000 : ℝ) (1585047249/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov199 hρ hρr (by linarith) hc

theorem cov197 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443045491/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886106603/2621440000 : ℝ) with hb | hb
  · exact ival (1443045491/1310720000 : ℝ) (2886106603/2621440000 : ℝ) (3962625933/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov198 hρ hρr (by linarith) hc

theorem cov196 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886075361/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443045491/1310720000 : ℝ) with hb | hb
  · exact ival (2886075361/2621440000 : ℝ) (1443045491/1310720000 : ℝ) (7925267487/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov197 hρ hρr (by linarith) hc

theorem cov195 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144302987/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886075361/2621440000 : ℝ) with hb | hb
  · exact ival (144302987/131072000 : ℝ) (2886075361/2621440000 : ℝ) (1981320777/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov196 hρ hρr (by linarith) hc

theorem cov194 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886044119/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144302987/131072000 : ℝ) with hb | hb
  · exact ival (2886044119/2621440000 : ℝ) (144302987/131072000 : ℝ) (7925298729/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov195 hρ hρr (by linarith) hc

theorem cov193 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1443014249/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886044119/2621440000 : ℝ) with hb | hb
  · exact ival (1443014249/1310720000 : ℝ) (2886044119/2621440000 : ℝ) (158506287/52428800 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov194 hρ hρr (by linarith) hc

theorem cov192 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2886012877/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1443014249/1310720000 : ℝ) with hb | hb
  · exact ival (2886012877/2621440000 : ℝ) (1443014249/1310720000 : ℝ) (7925329971/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov193 hρ hρr (by linarith) hc

theorem cov191 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360749657/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2886012877/2621440000 : ℝ) with hb | hb
  · exact ival (360749657/327680000 : ℝ) (2886012877/2621440000 : ℝ) (990668199/327680000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov192 hρ hρr (by linarith) hc

theorem cov190 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577196327/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360749657/327680000 : ℝ) with hb | hb
  · exact ival (577196327/524288000 : ℝ) (360749657/327680000 : ℝ) (7925361213/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov191 hρ hρr (by linarith) hc

theorem cov189 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442983007/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577196327/524288000 : ℝ) with hb | hb
  · exact ival (1442983007/1310720000 : ℝ) (577196327/524288000 : ℝ) (3962688417/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov190 hρ hρr (by linarith) hc

theorem cov188 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885950393/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442983007/1310720000 : ℝ) with hb | hb
  · exact ival (2885950393/2621440000 : ℝ) (1442983007/1310720000 : ℝ) (1585078491/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov189 hρ hρr (by linarith) hc

theorem cov187 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721483693/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885950393/2621440000 : ℝ) with hb | hb
  · exact ival (721483693/655360000 : ℝ) (2885950393/2621440000 : ℝ) (1981352019/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov188 hρ hρr (by linarith) hc

theorem cov186 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885919151/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721483693/655360000 : ℝ) with hb | hb
  · exact ival (2885919151/2621440000 : ℝ) (721483693/655360000 : ℝ) (7925423697/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov187 hρ hρr (by linarith) hc

theorem cov185 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288590353/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885919151/2621440000 : ℝ) with hb | hb
  · exact ival (288590353/262144000 : ℝ) (2885919151/2621440000 : ℝ) (3962719659/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov186 hρ hρr (by linarith) hc

theorem cov184 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885887909/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288590353/262144000 : ℝ) with hb | hb
  · exact ival (2885887909/2621440000 : ℝ) (288590353/262144000 : ℝ) (7925454939/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov185 hρ hρr (by linarith) hc

theorem cov183 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90183509/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885887909/2621440000 : ℝ) with hb | hb
  · exact ival (90183509/81920000 : ℝ) (2885887909/2621440000 : ℝ) (49534191/16384000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov184 hρ hρr (by linarith) hc

theorem cov182 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885856667/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90183509/81920000 : ℝ) with hb | hb
  · exact ival (2885856667/2621440000 : ℝ) (90183509/81920000 : ℝ) (7925486181/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov183 hρ hρr (by linarith) hc

theorem cov181 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442920523/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885856667/2621440000 : ℝ) with hb | hb
  · exact ival (1442920523/1310720000 : ℝ) (2885856667/2621440000 : ℝ) (3962750901/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov182 hρ hρr (by linarith) hc

theorem cov180 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115433017/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442920523/1310720000 : ℝ) with hb | hb
  · exact ival (115433017/104857600 : ℝ) (1442920523/1310720000 : ℝ) (7925517423/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov181 hρ hρr (by linarith) hc

theorem cov179 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721452451/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115433017/104857600 : ℝ) with hb | hb
  · exact ival (721452451/655360000 : ℝ) (115433017/104857600 : ℝ) (1981383261/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov180 hρ hρr (by linarith) hc

theorem cov178 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885794183/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721452451/655360000 : ℝ) with hb | hb
  · exact ival (2885794183/2621440000 : ℝ) (721452451/655360000 : ℝ) (1585109733/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov179 hρ hρr (by linarith) hc

theorem cov177 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442889281/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885794183/2621440000 : ℝ) with hb | hb
  · exact ival (1442889281/1310720000 : ℝ) (2885794183/2621440000 : ℝ) (3962782143/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov178 hρ hρr (by linarith) hc

theorem cov176 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885762941/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442889281/1310720000 : ℝ) with hb | hb
  · exact ival (2885762941/2621440000 : ℝ) (1442889281/1310720000 : ℝ) (7925579907/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov177 hρ hρr (by linarith) hc

theorem cov175 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72143683/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885762941/2621440000 : ℝ) with hb | hb
  · exact ival (72143683/65536000 : ℝ) (2885762941/2621440000 : ℝ) (990699441/327680000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov176 hρ hρr (by linarith) hc

theorem cov174 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885731699/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72143683/65536000 : ℝ) with hb | hb
  · exact ival (2885731699/2621440000 : ℝ) (72143683/65536000 : ℝ) (7925611149/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov175 hρ hρr (by linarith) hc

theorem cov173 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442858039/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885731699/2621440000 : ℝ) with hb | hb
  · exact ival (1442858039/1310720000 : ℝ) (2885731699/2621440000 : ℝ) (792562677/262144000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov174 hρ hρr (by linarith) hc

theorem cov172 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885700457/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442858039/1310720000 : ℝ) with hb | hb
  · exact ival (2885700457/2621440000 : ℝ) (1442858039/1310720000 : ℝ) (7925642391/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov173 hρ hρr (by linarith) hc

theorem cov171 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721421209/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885700457/2621440000 : ℝ) with hb | hb
  · exact ival (721421209/655360000 : ℝ) (2885700457/2621440000 : ℝ) (1981414503/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov172 hρ hρr (by linarith) hc

theorem cov170 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577133843/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721421209/655360000 : ℝ) with hb | hb
  · exact ival (577133843/524288000 : ℝ) (721421209/655360000 : ℝ) (7925673633/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov171 hρ hρr (by linarith) hc

theorem cov169 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442826797/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577133843/524288000 : ℝ) with hb | hb
  · exact ival (1442826797/1310720000 : ℝ) (577133843/524288000 : ℝ) (3962844627/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov170 hρ hρr (by linarith) hc

theorem cov168 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885637973/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442826797/1310720000 : ℝ) with hb | hb
  · exact ival (2885637973/2621440000 : ℝ) (1442826797/1310720000 : ℝ) (63405639/20971520 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov169 hρ hρr (by linarith) hc

theorem cov167 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180351397/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885637973/2621440000 : ℝ) with hb | hb
  · exact ival (180351397/163840000 : ℝ) (2885637973/2621440000 : ℝ) (495357531/163840000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov168 hρ hρr (by linarith) hc

theorem cov166 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885606731/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180351397/163840000 : ℝ) with hb | hb
  · exact ival (2885606731/2621440000 : ℝ) (180351397/163840000 : ℝ) (7925736117/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov167 hρ hρr (by linarith) hc

theorem cov165 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288559111/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885606731/2621440000 : ℝ) with hb | hb
  · exact ival (288559111/262144000 : ℝ) (2885606731/2621440000 : ℝ) (3962875869/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov166 hρ hρr (by linarith) hc

theorem cov164 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885575489/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288559111/262144000 : ℝ) with hb | hb
  · exact ival (2885575489/2621440000 : ℝ) (288559111/262144000 : ℝ) (7925767359/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov165 hρ hρr (by linarith) hc

theorem cov163 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721389967/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885575489/2621440000 : ℝ) with hb | hb
  · exact ival (721389967/655360000 : ℝ) (2885575489/2621440000 : ℝ) (396289149/131072000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov164 hρ hρr (by linarith) hc

theorem cov162 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885544247/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721389967/655360000 : ℝ) with hb | hb
  · exact ival (2885544247/2621440000 : ℝ) (721389967/655360000 : ℝ) (7925798601/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov163 hρ hρr (by linarith) hc

theorem cov161 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442764313/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885544247/2621440000 : ℝ) with hb | hb
  · exact ival (1442764313/1310720000 : ℝ) (2885544247/2621440000 : ℝ) (3962907111/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov162 hρ hρr (by linarith) hc

theorem cov160 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577102601/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442764313/1310720000 : ℝ) with hb | hb
  · exact ival (577102601/524288000 : ℝ) (1442764313/1310720000 : ℝ) (7925829843/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov161 hρ hρr (by linarith) hc

theorem cov159 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360687173/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577102601/524288000 : ℝ) with hb | hb
  · exact ival (360687173/327680000 : ℝ) (577102601/524288000 : ℝ) (990730683/327680000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov160 hρ hρr (by linarith) hc

theorem cov158 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885481763/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360687173/327680000 : ℝ) with hb | hb
  · exact ival (2885481763/2621440000 : ℝ) (360687173/327680000 : ℝ) (1585172217/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov159 hρ hρr (by linarith) hc

theorem cov157 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442733071/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885481763/2621440000 : ℝ) with hb | hb
  · exact ival (1442733071/1310720000 : ℝ) (2885481763/2621440000 : ℝ) (3962938353/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov158 hρ hρr (by linarith) hc

theorem cov156 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885450521/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442733071/1310720000 : ℝ) with hb | hb
  · exact ival (2885450521/2621440000 : ℝ) (1442733071/1310720000 : ℝ) (7925892327/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov157 hρ hρr (by linarith) hc

theorem cov155 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28854349/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885450521/2621440000 : ℝ) with hb | hb
  · exact ival (28854349/26214400 : ℝ) (2885450521/2621440000 : ℝ) (1981476987/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov156 hρ hρr (by linarith) hc

theorem cov154 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885419279/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28854349/26214400 : ℝ) with hb | hb
  · exact ival (2885419279/2621440000 : ℝ) (28854349/26214400 : ℝ) (7925923569/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov155 hρ hρr (by linarith) hc

theorem cov153 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442701829/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885419279/2621440000 : ℝ) with hb | hb
  · exact ival (1442701829/1310720000 : ℝ) (2885419279/2621440000 : ℝ) (792593919/262144000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov154 hρ hρr (by linarith) hc

theorem cov152 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885388037/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442701829/1310720000 : ℝ) with hb | hb
  · exact ival (2885388037/2621440000 : ℝ) (1442701829/1310720000 : ℝ) (7925954811/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov153 hρ hρr (by linarith) hc

theorem cov151 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5635493/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885388037/2621440000 : ℝ) with hb | hb
  · exact ival (5635493/5120000 : ℝ) (2885388037/2621440000 : ℝ) (15480411/5120000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov152 hρ hρr (by linarith) hc

theorem cov150 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577071359/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5635493/5120000 : ℝ) with hb | hb
  · exact ival (577071359/524288000 : ℝ) (5635493/5120000 : ℝ) (7925986053/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov151 hρ hρr (by linarith) hc

theorem cov149 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442670587/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577071359/524288000 : ℝ) with hb | hb
  · exact ival (1442670587/1310720000 : ℝ) (577071359/524288000 : ℝ) (3963000837/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov150 hρ hρr (by linarith) hc

theorem cov148 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885325553/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442670587/1310720000 : ℝ) with hb | hb
  · exact ival (2885325553/2621440000 : ℝ) (1442670587/1310720000 : ℝ) (1585203459/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov149 hρ hρr (by linarith) hc

theorem cov147 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721327483/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885325553/2621440000 : ℝ) with hb | hb
  · exact ival (721327483/655360000 : ℝ) (2885325553/2621440000 : ℝ) (1981508229/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov148 hρ hρr (by linarith) hc

theorem cov146 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885294311/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721327483/655360000 : ℝ) with hb | hb
  · exact ival (2885294311/2621440000 : ℝ) (721327483/655360000 : ℝ) (7926048537/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov147 hρ hρr (by linarith) hc

theorem cov145 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288527869/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885294311/2621440000 : ℝ) with hb | hb
  · exact ival (288527869/262144000 : ℝ) (2885294311/2621440000 : ℝ) (3963032079/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov146 hρ hρr (by linarith) hc

theorem cov144 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885263069/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288527869/262144000 : ℝ) with hb | hb
  · exact ival (2885263069/2621440000 : ℝ) (288527869/262144000 : ℝ) (7926079779/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov145 hρ hρr (by linarith) hc

theorem cov143 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360655931/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885263069/2621440000 : ℝ) with hb | hb
  · exact ival (360655931/327680000 : ℝ) (2885263069/2621440000 : ℝ) (39630477/13107200 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov144 hρ hρr (by linarith) hc

theorem cov142 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885231827/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360655931/327680000 : ℝ) with hb | hb
  · exact ival (2885231827/2621440000 : ℝ) (360655931/327680000 : ℝ) (7926111021/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov143 hρ hρr (by linarith) hc

theorem cov141 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442608103/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885231827/2621440000 : ℝ) with hb | hb
  · exact ival (1442608103/1310720000 : ℝ) (2885231827/2621440000 : ℝ) (3963063321/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov142 hρ hρr (by linarith) hc

theorem cov140 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (577040117/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442608103/1310720000 : ℝ) with hb | hb
  · exact ival (577040117/524288000 : ℝ) (1442608103/1310720000 : ℝ) (7926142263/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov141 hρ hρr (by linarith) hc

theorem cov139 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721296241/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (577040117/524288000 : ℝ) with hb | hb
  · exact ival (721296241/655360000 : ℝ) (577040117/524288000 : ℝ) (1981539471/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov140 hρ hρr (by linarith) hc

theorem cov138 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885169343/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721296241/655360000 : ℝ) with hb | hb
  · exact ival (2885169343/2621440000 : ℝ) (721296241/655360000 : ℝ) (1585234701/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov139 hρ hρr (by linarith) hc

theorem cov137 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442576861/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885169343/2621440000 : ℝ) with hb | hb
  · exact ival (1442576861/1310720000 : ℝ) (2885169343/2621440000 : ℝ) (3963094563/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov138 hρ hρr (by linarith) hc

theorem cov136 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885138101/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442576861/1310720000 : ℝ) with hb | hb
  · exact ival (2885138101/2621440000 : ℝ) (1442576861/1310720000 : ℝ) (7926204747/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov137 hρ hρr (by linarith) hc

theorem cov135 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36064031/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885138101/2621440000 : ℝ) with hb | hb
  · exact ival (36064031/32768000 : ℝ) (2885138101/2621440000 : ℝ) (495388773/163840000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov136 hρ hρr (by linarith) hc

theorem cov134 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885106859/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36064031/32768000 : ℝ) with hb | hb
  · exact ival (2885106859/2621440000 : ℝ) (36064031/32768000 : ℝ) (7926235989/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov135 hρ hρr (by linarith) hc

theorem cov133 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442545619/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885106859/2621440000 : ℝ) with hb | hb
  · exact ival (1442545619/1310720000 : ℝ) (2885106859/2621440000 : ℝ) (792625161/262144000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov134 hρ hρr (by linarith) hc

theorem cov132 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885075617/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442545619/1310720000 : ℝ) with hb | hb
  · exact ival (2885075617/2621440000 : ℝ) (1442545619/1310720000 : ℝ) (7926267231/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov133 hρ hρr (by linarith) hc

theorem cov131 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721264999/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885075617/2621440000 : ℝ) with hb | hb
  · exact ival (721264999/655360000 : ℝ) (2885075617/2621440000 : ℝ) (1981570713/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov132 hρ hρr (by linarith) hc

theorem cov130 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4616071/4194304 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721264999/655360000 : ℝ) with hb | hb
  · exact ival (4616071/4194304 : ℝ) (721264999/655360000 : ℝ) (7926298473/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov131 hρ hρr (by linarith) hc

theorem cov129 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442514377/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4616071/4194304 : ℝ) with hb | hb
  · exact ival (1442514377/1310720000 : ℝ) (4616071/4194304 : ℝ) (3963157047/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov130 hρ hρr (by linarith) hc

theorem cov128 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2885013133/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442514377/1310720000 : ℝ) with hb | hb
  · exact ival (2885013133/2621440000 : ℝ) (1442514377/1310720000 : ℝ) (1585265943/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov129 hρ hρr (by linarith) hc

theorem cov127 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360624689/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2885013133/2621440000 : ℝ) with hb | hb
  · exact ival (360624689/327680000 : ℝ) (2885013133/2621440000 : ℝ) (990793167/327680000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov128 hρ hρr (by linarith) hc

theorem cov126 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884981891/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360624689/327680000 : ℝ) with hb | hb
  · exact ival (2884981891/2621440000 : ℝ) (360624689/327680000 : ℝ) (7926360957/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov127 hρ hρr (by linarith) hc

theorem cov125 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288496627/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884981891/2621440000 : ℝ) with hb | hb
  · exact ival (288496627/262144000 : ℝ) (2884981891/2621440000 : ℝ) (3963188289/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov126 hρ hρr (by linarith) hc

theorem cov124 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884950649/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288496627/262144000 : ℝ) with hb | hb
  · exact ival (2884950649/2621440000 : ℝ) (288496627/262144000 : ℝ) (7926392199/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov125 hρ hρr (by linarith) hc

theorem cov123 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721233757/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884950649/2621440000 : ℝ) with hb | hb
  · exact ival (721233757/655360000 : ℝ) (2884950649/2621440000 : ℝ) (396320391/131072000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov124 hρ hρr (by linarith) hc

theorem cov122 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884919407/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721233757/655360000 : ℝ) with hb | hb
  · exact ival (2884919407/2621440000 : ℝ) (721233757/655360000 : ℝ) (7926423441/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov123 hρ hρr (by linarith) hc

theorem cov121 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442451893/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884919407/2621440000 : ℝ) with hb | hb
  · exact ival (1442451893/1310720000 : ℝ) (2884919407/2621440000 : ℝ) (3963219531/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov122 hρ hρr (by linarith) hc

theorem cov120 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576977633/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442451893/1310720000 : ℝ) with hb | hb
  · exact ival (576977633/524288000 : ℝ) (1442451893/1310720000 : ℝ) (7926454683/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov121 hρ hρr (by linarith) hc

theorem cov119 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90152267/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576977633/524288000 : ℝ) with hb | hb
  · exact ival (90152267/81920000 : ℝ) (576977633/524288000 : ℝ) (247702197/81920000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov120 hρ hρr (by linarith) hc

theorem cov118 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884856923/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90152267/81920000 : ℝ) with hb | hb
  · exact ival (2884856923/2621440000 : ℝ) (90152267/81920000 : ℝ) (317059437/104857600 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov119 hρ hρr (by linarith) hc

theorem cov117 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442420651/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884856923/2621440000 : ℝ) with hb | hb
  · exact ival (1442420651/1310720000 : ℝ) (2884856923/2621440000 : ℝ) (3963250773/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov118 hρ hρr (by linarith) hc

theorem cov116 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884825681/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442420651/1310720000 : ℝ) with hb | hb
  · exact ival (2884825681/2621440000 : ℝ) (1442420651/1310720000 : ℝ) (7926517167/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov117 hρ hρr (by linarith) hc

theorem cov115 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144240503/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884825681/2621440000 : ℝ) with hb | hb
  · exact ival (144240503/131072000 : ℝ) (2884825681/2621440000 : ℝ) (1981633197/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov116 hρ hρr (by linarith) hc

theorem cov114 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884794439/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144240503/131072000 : ℝ) with hb | hb
  · exact ival (2884794439/2621440000 : ℝ) (144240503/131072000 : ℝ) (7926548409/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov115 hρ hρr (by linarith) hc

theorem cov113 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442389409/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884794439/2621440000 : ℝ) with hb | hb
  · exact ival (1442389409/1310720000 : ℝ) (2884794439/2621440000 : ℝ) (792656403/262144000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov114 hρ hρr (by linarith) hc

theorem cov112 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884763197/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442389409/1310720000 : ℝ) with hb | hb
  · exact ival (2884763197/2621440000 : ℝ) (1442389409/1310720000 : ℝ) (7926579651/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov113 hρ hρr (by linarith) hc

theorem cov111 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360593447/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884763197/2621440000 : ℝ) with hb | hb
  · exact ival (360593447/327680000 : ℝ) (2884763197/2621440000 : ℝ) (990824409/327680000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov112 hρ hρr (by linarith) hc

theorem cov110 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576946391/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360593447/327680000 : ℝ) with hb | hb
  · exact ival (576946391/524288000 : ℝ) (360593447/327680000 : ℝ) (7926610893/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov111 hρ hρr (by linarith) hc

theorem cov109 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442358167/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576946391/524288000 : ℝ) with hb | hb
  · exact ival (1442358167/1310720000 : ℝ) (576946391/524288000 : ℝ) (3963313257/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov110 hρ hρr (by linarith) hc

theorem cov108 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884700713/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442358167/1310720000 : ℝ) with hb | hb
  · exact ival (2884700713/2621440000 : ℝ) (1442358167/1310720000 : ℝ) (1585328427/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov109 hρ hρr (by linarith) hc

theorem cov107 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721171273/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884700713/2621440000 : ℝ) with hb | hb
  · exact ival (721171273/655360000 : ℝ) (2884700713/2621440000 : ℝ) (1981664439/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov108 hρ hρr (by linarith) hc

theorem cov106 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884669471/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721171273/655360000 : ℝ) with hb | hb
  · exact ival (2884669471/2621440000 : ℝ) (721171273/655360000 : ℝ) (7926673377/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov107 hρ hρr (by linarith) hc

theorem cov105 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57693077/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884669471/2621440000 : ℝ) with hb | hb
  · exact ival (57693077/52428800 : ℝ) (2884669471/2621440000 : ℝ) (3963344499/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov106 hρ hρr (by linarith) hc

theorem cov104 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884638229/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57693077/52428800 : ℝ) with hb | hb
  · exact ival (2884638229/2621440000 : ℝ) (57693077/52428800 : ℝ) (7926704619/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov105 hρ hρr (by linarith) hc

theorem cov103 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180288913/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884638229/2621440000 : ℝ) with hb | hb
  · exact ival (180288913/163840000 : ℝ) (2884638229/2621440000 : ℝ) (99084003/32768000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov104 hρ hρr (by linarith) hc

theorem cov102 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884606987/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180288913/163840000 : ℝ) with hb | hb
  · exact ival (2884606987/2621440000 : ℝ) (180288913/163840000 : ℝ) (7926735861/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov103 hρ hρr (by linarith) hc

theorem cov101 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442295683/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884606987/2621440000 : ℝ) with hb | hb
  · exact ival (1442295683/1310720000 : ℝ) (2884606987/2621440000 : ℝ) (3963375741/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov102 hρ hρr (by linarith) hc

theorem cov100 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576915149/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442295683/1310720000 : ℝ) with hb | hb
  · exact ival (576915149/524288000 : ℝ) (1442295683/1310720000 : ℝ) (7926767103/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov101 hρ hρr (by linarith) hc

theorem cov99 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721140031/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576915149/524288000 : ℝ) with hb | hb
  · exact ival (721140031/655360000 : ℝ) (576915149/524288000 : ℝ) (1981695681/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov100 hρ hρr (by linarith) hc

theorem cov98 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884544503/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721140031/655360000 : ℝ) with hb | hb
  · exact ival (2884544503/2621440000 : ℝ) (721140031/655360000 : ℝ) (1585359669/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov99 hρ hρr (by linarith) hc

theorem cov97 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442264441/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884544503/2621440000 : ℝ) with hb | hb
  · exact ival (1442264441/1310720000 : ℝ) (2884544503/2621440000 : ℝ) (3963406983/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov98 hρ hρr (by linarith) hc

theorem cov96 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884513261/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442264441/1310720000 : ℝ) with hb | hb
  · exact ival (2884513261/2621440000 : ℝ) (1442264441/1310720000 : ℝ) (7926829587/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov97 hρ hρr (by linarith) hc

theorem cov95 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72112441/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884513261/2621440000 : ℝ) with hb | hb
  · exact ival (72112441/65536000 : ℝ) (2884513261/2621440000 : ℝ) (990855651/327680000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov96 hρ hρr (by linarith) hc

theorem cov94 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884482019/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72112441/65536000 : ℝ) with hb | hb
  · exact ival (2884482019/2621440000 : ℝ) (72112441/65536000 : ℝ) (7926860829/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov95 hρ hρr (by linarith) hc

theorem cov93 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442233199/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884482019/2621440000 : ℝ) with hb | hb
  · exact ival (1442233199/1310720000 : ℝ) (2884482019/2621440000 : ℝ) (158537529/52428800 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov94 hρ hρr (by linarith) hc

theorem cov92 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884450777/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442233199/1310720000 : ℝ) with hb | hb
  · exact ival (2884450777/2621440000 : ℝ) (1442233199/1310720000 : ℝ) (7926892071/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov93 hρ hρr (by linarith) hc

theorem cov91 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721108789/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884450777/2621440000 : ℝ) with hb | hb
  · exact ival (721108789/655360000 : ℝ) (2884450777/2621440000 : ℝ) (1981726923/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov92 hρ hρr (by linarith) hc

theorem cov90 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576883907/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721108789/655360000 : ℝ) with hb | hb
  · exact ival (576883907/524288000 : ℝ) (721108789/655360000 : ℝ) (7926923313/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov91 hρ hρr (by linarith) hc

theorem cov89 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442201957/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576883907/524288000 : ℝ) with hb | hb
  · exact ival (1442201957/1310720000 : ℝ) (576883907/524288000 : ℝ) (3963469467/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov90 hρ hρr (by linarith) hc

theorem cov88 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884388293/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442201957/1310720000 : ℝ) with hb | hb
  · exact ival (2884388293/2621440000 : ℝ) (1442201957/1310720000 : ℝ) (1585390911/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov89 hρ hρr (by linarith) hc

theorem cov87 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45068323/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884388293/2621440000 : ℝ) with hb | hb
  · exact ival (45068323/40960000 : ℝ) (2884388293/2621440000 : ℝ) (123858909/40960000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov88 hρ hρr (by linarith) hc

theorem cov86 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884357051/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45068323/40960000 : ℝ) with hb | hb
  · exact ival (2884357051/2621440000 : ℝ) (45068323/40960000 : ℝ) (7926985797/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov87 hρ hρr (by linarith) hc

theorem cov85 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288434143/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884357051/2621440000 : ℝ) with hb | hb
  · exact ival (288434143/262144000 : ℝ) (2884357051/2621440000 : ℝ) (3963500709/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov86 hρ hρr (by linarith) hc

theorem cov84 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884325809/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288434143/262144000 : ℝ) with hb | hb
  · exact ival (2884325809/2621440000 : ℝ) (288434143/262144000 : ℝ) (7927017039/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov85 hρ hρr (by linarith) hc

theorem cov83 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721077547/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884325809/2621440000 : ℝ) with hb | hb
  · exact ival (721077547/655360000 : ℝ) (2884325809/2621440000 : ℝ) (396351633/131072000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov84 hρ hρr (by linarith) hc

theorem cov82 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884294567/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721077547/655360000 : ℝ) with hb | hb
  · exact ival (2884294567/2621440000 : ℝ) (721077547/655360000 : ℝ) (7927048281/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov83 hρ hρr (by linarith) hc

theorem cov81 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442139473/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884294567/2621440000 : ℝ) with hb | hb
  · exact ival (1442139473/1310720000 : ℝ) (2884294567/2621440000 : ℝ) (3963531951/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov82 hρ hρr (by linarith) hc

theorem cov80 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115370533/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442139473/1310720000 : ℝ) with hb | hb
  · exact ival (115370533/104857600 : ℝ) (1442139473/1310720000 : ℝ) (7927079523/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov81 hρ hρr (by linarith) hc

theorem cov79 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360530963/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115370533/104857600 : ℝ) with hb | hb
  · exact ival (360530963/327680000 : ℝ) (115370533/104857600 : ℝ) (990886893/327680000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov80 hρ hρr (by linarith) hc

theorem cov78 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884232083/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360530963/327680000 : ℝ) with hb | hb
  · exact ival (2884232083/2621440000 : ℝ) (360530963/327680000 : ℝ) (1585422153/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov79 hρ hρr (by linarith) hc

theorem cov77 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442108231/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884232083/2621440000 : ℝ) with hb | hb
  · exact ival (1442108231/1310720000 : ℝ) (2884232083/2621440000 : ℝ) (3963563193/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov78 hρ hρr (by linarith) hc

theorem cov76 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884200841/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442108231/1310720000 : ℝ) with hb | hb
  · exact ival (2884200841/2621440000 : ℝ) (1442108231/1310720000 : ℝ) (7927142007/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov77 hρ hρr (by linarith) hc

theorem cov75 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144209261/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884200841/2621440000 : ℝ) with hb | hb
  · exact ival (144209261/131072000 : ℝ) (2884200841/2621440000 : ℝ) (1981789407/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov76 hρ hρr (by linarith) hc

theorem cov74 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884169599/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144209261/131072000 : ℝ) with hb | hb
  · exact ival (2884169599/2621440000 : ℝ) (144209261/131072000 : ℝ) (7927173249/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov75 hρ hρr (by linarith) hc

theorem cov73 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442076989/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884169599/2621440000 : ℝ) with hb | hb
  · exact ival (1442076989/1310720000 : ℝ) (2884169599/2621440000 : ℝ) (792718887/262144000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov74 hρ hρr (by linarith) hc

theorem cov72 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884138357/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442076989/1310720000 : ℝ) with hb | hb
  · exact ival (2884138357/2621440000 : ℝ) (1442076989/1310720000 : ℝ) (7927204491/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov73 hρ hρr (by linarith) hc

theorem cov71 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180257671/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884138357/2621440000 : ℝ) with hb | hb
  · exact ival (180257671/163840000 : ℝ) (2884138357/2621440000 : ℝ) (495451257/163840000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov72 hρ hρr (by linarith) hc

theorem cov70 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576821423/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180257671/163840000 : ℝ) with hb | hb
  · exact ival (576821423/524288000 : ℝ) (180257671/163840000 : ℝ) (7927235733/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov71 hρ hρr (by linarith) hc

theorem cov69 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1442045747/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576821423/524288000 : ℝ) with hb | hb
  · exact ival (1442045747/1310720000 : ℝ) (576821423/524288000 : ℝ) (3963625677/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov70 hρ hρr (by linarith) hc

theorem cov68 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884075873/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1442045747/1310720000 : ℝ) with hb | hb
  · exact ival (2884075873/2621440000 : ℝ) (1442045747/1310720000 : ℝ) (317090679/104857600 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov69 hρ hρr (by linarith) hc

theorem cov67 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (721015063/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884075873/2621440000 : ℝ) with hb | hb
  · exact ival (721015063/655360000 : ℝ) (2884075873/2621440000 : ℝ) (1981820649/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov68 hρ hρr (by linarith) hc

theorem cov66 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884044631/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (721015063/655360000 : ℝ) with hb | hb
  · exact ival (2884044631/2621440000 : ℝ) (721015063/655360000 : ℝ) (7927298217/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov67 hρ hρr (by linarith) hc

theorem cov65 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288402901/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884044631/2621440000 : ℝ) with hb | hb
  · exact ival (288402901/262144000 : ℝ) (2884044631/2621440000 : ℝ) (3963656919/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov66 hρ hρr (by linarith) hc

theorem cov64 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2884013389/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288402901/262144000 : ℝ) with hb | hb
  · exact ival (2884013389/2621440000 : ℝ) (288402901/262144000 : ℝ) (7927329459/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov65 hρ hρr (by linarith) hc

theorem cov63 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360499721/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2884013389/2621440000 : ℝ) with hb | hb
  · exact ival (360499721/327680000 : ℝ) (2884013389/2621440000 : ℝ) (198183627/65536000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov64 hρ hρr (by linarith) hc

theorem cov62 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883982147/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360499721/327680000 : ℝ) with hb | hb
  · exact ival (2883982147/2621440000 : ℝ) (360499721/327680000 : ℝ) (7927360701/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov63 hρ hρr (by linarith) hc

theorem cov61 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441983263/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883982147/2621440000 : ℝ) with hb | hb
  · exact ival (1441983263/1310720000 : ℝ) (2883982147/2621440000 : ℝ) (3963688161/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov62 hρ hρr (by linarith) hc

theorem cov60 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576790181/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441983263/1310720000 : ℝ) with hb | hb
  · exact ival (576790181/524288000 : ℝ) (1441983263/1310720000 : ℝ) (7927391943/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov61 hρ hρr (by linarith) hc

theorem cov59 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720983821/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576790181/524288000 : ℝ) with hb | hb
  · exact ival (720983821/655360000 : ℝ) (576790181/524288000 : ℝ) (1981851891/655360000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov60 hρ hρr (by linarith) hc

theorem cov58 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883919663/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720983821/655360000 : ℝ) with hb | hb
  · exact ival (2883919663/2621440000 : ℝ) (720983821/655360000 : ℝ) (1585484637/524288000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov59 hρ hρr (by linarith) hc

theorem cov57 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441952021/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883919663/2621440000 : ℝ) with hb | hb
  · exact ival (1441952021/1310720000 : ℝ) (2883919663/2621440000 : ℝ) (3963719403/1310720000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov58 hρ hρr (by linarith) hc

theorem cov56 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883888421/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441952021/1310720000 : ℝ) with hb | hb
  · exact ival (2883888421/2621440000 : ℝ) (1441952021/1310720000 : ℝ) (7927454427/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov57 hρ hρr (by linarith) hc

theorem cov55 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3604841/3276800 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883888421/2621440000 : ℝ) with hb | hb
  · exact ival (3604841/3276800 : ℝ) (2883888421/2621440000 : ℝ) (247733439/81920000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov56 hρ hρr (by linarith) hc

theorem cov54 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883857179/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3604841/3276800 : ℝ) with hb | hb
  · exact ival (2883857179/2621440000 : ℝ) (3604841/3276800 : ℝ) (7927485669/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov55 hρ hρr (by linarith) hc

theorem cov53 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441920779/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883857179/2621440000 : ℝ) with hb | hb
  · exact ival (1441920779/1310720000 : ℝ) (2883857179/2621440000 : ℝ) (792750129/262144000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov54 hρ hρr (by linarith) hc

theorem cov52 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883825937/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441920779/1310720000 : ℝ) with hb | hb
  · exact ival (2883825937/2621440000 : ℝ) (1441920779/1310720000 : ℝ) (7927516911/2621440000 : ℝ) (1127/1024 : ℝ) (387/128 : ℝ) (191685417/2000000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov53 hρ hρr (by linarith) hc

theorem cov51 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720952579/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883825937/2621440000 : ℝ) with hb | hb
  · exact ival (720952579/655360000 : ℝ) (2883825937/2621440000 : ℝ) (1981883133/655360000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov52 hρ hρr (by linarith) hc

theorem cov50 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576758939/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720952579/655360000 : ℝ) with hb | hb
  · exact ival (576758939/524288000 : ℝ) (720952579/655360000 : ℝ) (7927548153/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov51 hρ hρr (by linarith) hc

theorem cov49 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441889537/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576758939/524288000 : ℝ) with hb | hb
  · exact ival (1441889537/1310720000 : ℝ) (576758939/524288000 : ℝ) (3963781887/1310720000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov50 hρ hρr (by linarith) hc

theorem cov48 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883763453/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441889537/1310720000 : ℝ) with hb | hb
  · exact ival (2883763453/2621440000 : ℝ) (1441889537/1310720000 : ℝ) (1585515879/524288000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov49 hρ hρr (by linarith) hc

theorem cov47 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360468479/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883763453/2621440000 : ℝ) with hb | hb
  · exact ival (360468479/327680000 : ℝ) (2883763453/2621440000 : ℝ) (990949377/327680000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov48 hρ hρr (by linarith) hc

theorem cov46 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883732211/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360468479/327680000 : ℝ) with hb | hb
  · exact ival (2883732211/2621440000 : ℝ) (360468479/327680000 : ℝ) (7927610637/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov47 hρ hρr (by linarith) hc

theorem cov45 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288371659/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883732211/2621440000 : ℝ) with hb | hb
  · exact ival (288371659/262144000 : ℝ) (2883732211/2621440000 : ℝ) (3963813129/1310720000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov46 hρ hρr (by linarith) hc

theorem cov44 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883700969/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288371659/262144000 : ℝ) with hb | hb
  · exact ival (2883700969/2621440000 : ℝ) (288371659/262144000 : ℝ) (7927641879/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov45 hρ hρr (by linarith) hc

theorem cov43 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720921337/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883700969/2621440000 : ℝ) with hb | hb
  · exact ival (720921337/655360000 : ℝ) (2883700969/2621440000 : ℝ) (3171063/1048576 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov44 hρ hρr (by linarith) hc

theorem cov42 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883669727/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720921337/655360000 : ℝ) with hb | hb
  · exact ival (2883669727/2621440000 : ℝ) (720921337/655360000 : ℝ) (7927673121/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov43 hρ hρr (by linarith) hc

theorem cov41 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441827053/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883669727/2621440000 : ℝ) with hb | hb
  · exact ival (1441827053/1310720000 : ℝ) (2883669727/2621440000 : ℝ) (3963844371/1310720000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov42 hρ hρr (by linarith) hc

theorem cov40 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576727697/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441827053/1310720000 : ℝ) with hb | hb
  · exact ival (576727697/524288000 : ℝ) (1441827053/1310720000 : ℝ) (7927704363/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov41 hρ hρr (by linarith) hc

theorem cov39 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180226429/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576727697/524288000 : ℝ) with hb | hb
  · exact ival (180226429/163840000 : ℝ) (576727697/524288000 : ℝ) (495482499/163840000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov40 hρ hρr (by linarith) hc

theorem cov38 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883607243/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180226429/163840000 : ℝ) with hb | hb
  · exact ival (2883607243/2621440000 : ℝ) (180226429/163840000 : ℝ) (1585547121/524288000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov39 hρ hρr (by linarith) hc

theorem cov37 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441795811/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883607243/2621440000 : ℝ) with hb | hb
  · exact ival (1441795811/1310720000 : ℝ) (2883607243/2621440000 : ℝ) (3963875613/1310720000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov38 hρ hρr (by linarith) hc

theorem cov36 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883576001/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441795811/1310720000 : ℝ) with hb | hb
  · exact ival (2883576001/2621440000 : ℝ) (1441795811/1310720000 : ℝ) (7927766847/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov37 hρ hρr (by linarith) hc

theorem cov35 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144178019/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883576001/2621440000 : ℝ) with hb | hb
  · exact ival (144178019/131072000 : ℝ) (2883576001/2621440000 : ℝ) (1981945617/655360000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov36 hρ hρr (by linarith) hc

theorem cov34 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883544759/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144178019/131072000 : ℝ) with hb | hb
  · exact ival (2883544759/2621440000 : ℝ) (144178019/131072000 : ℝ) (7927798089/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov35 hρ hρr (by linarith) hc

theorem cov33 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441764569/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883544759/2621440000 : ℝ) with hb | hb
  · exact ival (1441764569/1310720000 : ℝ) (2883544759/2621440000 : ℝ) (792781371/262144000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov34 hρ hρr (by linarith) hc

theorem cov32 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883513517/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441764569/1310720000 : ℝ) with hb | hb
  · exact ival (2883513517/2621440000 : ℝ) (1441764569/1310720000 : ℝ) (7927829331/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov33 hρ hρr (by linarith) hc

theorem cov31 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360437237/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883513517/2621440000 : ℝ) with hb | hb
  · exact ival (360437237/327680000 : ℝ) (2883513517/2621440000 : ℝ) (990980619/327680000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov32 hρ hρr (by linarith) hc

theorem cov30 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115339291/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360437237/327680000 : ℝ) with hb | hb
  · exact ival (115339291/104857600 : ℝ) (360437237/327680000 : ℝ) (7927860573/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov31 hρ hρr (by linarith) hc

theorem cov29 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441733327/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115339291/104857600 : ℝ) with hb | hb
  · exact ival (1441733327/1310720000 : ℝ) (115339291/104857600 : ℝ) (3963938097/1310720000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov30 hρ hρr (by linarith) hc

theorem cov28 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883451033/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441733327/1310720000 : ℝ) with hb | hb
  · exact ival (2883451033/2621440000 : ℝ) (1441733327/1310720000 : ℝ) (1585578363/524288000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov29 hρ hρr (by linarith) hc

theorem cov27 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720858853/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883451033/2621440000 : ℝ) with hb | hb
  · exact ival (720858853/655360000 : ℝ) (2883451033/2621440000 : ℝ) (1981976859/655360000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov28 hρ hρr (by linarith) hc

theorem cov26 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883419791/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720858853/655360000 : ℝ) with hb | hb
  · exact ival (2883419791/2621440000 : ℝ) (720858853/655360000 : ℝ) (7927923057/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov27 hρ hρr (by linarith) hc

theorem cov25 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288340417/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883419791/2621440000 : ℝ) with hb | hb
  · exact ival (288340417/262144000 : ℝ) (2883419791/2621440000 : ℝ) (3963969339/1310720000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov26 hρ hρr (by linarith) hc

theorem cov24 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883388549/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288340417/262144000 : ℝ) with hb | hb
  · exact ival (2883388549/2621440000 : ℝ) (288340417/262144000 : ℝ) (7927954299/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov25 hρ hρr (by linarith) hc

theorem cov23 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22526351/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883388549/2621440000 : ℝ) with hb | hb
  · exact ival (22526351/20480000 : ℝ) (2883388549/2621440000 : ℝ) (12387453/4096000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov24 hρ hρr (by linarith) hc

theorem cov22 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883357307/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22526351/20480000 : ℝ) with hb | hb
  · exact ival (2883357307/2621440000 : ℝ) (22526351/20480000 : ℝ) (7927985541/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov23 hρ hρr (by linarith) hc

theorem cov21 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441670843/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883357307/2621440000 : ℝ) with hb | hb
  · exact ival (1441670843/1310720000 : ℝ) (2883357307/2621440000 : ℝ) (3964000581/1310720000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov22 hρ hρr (by linarith) hc

theorem cov20 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576665213/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441670843/1310720000 : ℝ) with hb | hb
  · exact ival (576665213/524288000 : ℝ) (1441670843/1310720000 : ℝ) (7928016783/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov21 hρ hρr (by linarith) hc

theorem cov19 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720827611/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576665213/524288000 : ℝ) with hb | hb
  · exact ival (720827611/655360000 : ℝ) (576665213/524288000 : ℝ) (1982008101/655360000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov20 hρ hρr (by linarith) hc

theorem cov18 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883294823/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720827611/655360000 : ℝ) with hb | hb
  · exact ival (2883294823/2621440000 : ℝ) (720827611/655360000 : ℝ) (317121921/104857600 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov19 hρ hρr (by linarith) hc

theorem cov17 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441639601/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883294823/2621440000 : ℝ) with hb | hb
  · exact ival (1441639601/1310720000 : ℝ) (2883294823/2621440000 : ℝ) (3964031823/1310720000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov18 hρ hρr (by linarith) hc

theorem cov16 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883263581/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441639601/1310720000 : ℝ) with hb | hb
  · exact ival (2883263581/2621440000 : ℝ) (1441639601/1310720000 : ℝ) (7928079267/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov17 hρ hρr (by linarith) hc

theorem cov15 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72081199/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883263581/2621440000 : ℝ) with hb | hb
  · exact ival (72081199/65536000 : ℝ) (2883263581/2621440000 : ℝ) (991011861/327680000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov16 hρ hρr (by linarith) hc

theorem cov14 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883232339/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72081199/65536000 : ℝ) with hb | hb
  · exact ival (2883232339/2621440000 : ℝ) (72081199/65536000 : ℝ) (7928110509/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov15 hρ hρr (by linarith) hc

theorem cov13 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441608359/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883232339/2621440000 : ℝ) with hb | hb
  · exact ival (1441608359/1310720000 : ℝ) (2883232339/2621440000 : ℝ) (792812613/262144000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov14 hρ hρr (by linarith) hc

theorem cov12 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883201097/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441608359/1310720000 : ℝ) with hb | hb
  · exact ival (2883201097/2621440000 : ℝ) (1441608359/1310720000 : ℝ) (7928141751/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov13 hρ hρr (by linarith) hc

theorem cov11 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720796369/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883201097/2621440000 : ℝ) with hb | hb
  · exact ival (720796369/655360000 : ℝ) (2883201097/2621440000 : ℝ) (1982039343/655360000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov12 hρ hρr (by linarith) hc

theorem cov10 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576633971/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720796369/655360000 : ℝ) with hb | hb
  · exact ival (576633971/524288000 : ℝ) (720796369/655360000 : ℝ) (7928172993/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov11 hρ hρr (by linarith) hc

theorem cov9 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441577117/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576633971/524288000 : ℝ) with hb | hb
  · exact ival (1441577117/1310720000 : ℝ) (576633971/524288000 : ℝ) (3964094307/1310720000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov10 hρ hρr (by linarith) hc

theorem cov8 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883138613/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441577117/1310720000 : ℝ) with hb | hb
  · exact ival (2883138613/2621440000 : ℝ) (1441577117/1310720000 : ℝ) (1585640847/524288000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov9 hρ hρr (by linarith) hc

theorem cov7 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180195187/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883138613/2621440000 : ℝ) with hb | hb
  · exact ival (180195187/163840000 : ℝ) (2883138613/2621440000 : ℝ) (495513741/163840000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov8 hρ hρr (by linarith) hc

theorem cov6 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883107371/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180195187/163840000 : ℝ) with hb | hb
  · exact ival (2883107371/2621440000 : ℝ) (180195187/163840000 : ℝ) (7928235477/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov7 hρ hρr (by linarith) hc

theorem cov5 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11532367/10485760 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883107371/2621440000 : ℝ) with hb | hb
  · exact ival (11532367/10485760 : ℝ) (2883107371/2621440000 : ℝ) (3964125549/1310720000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov6 hρ hρr (by linarith) hc

theorem cov4 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883076129/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11532367/10485760 : ℝ) with hb | hb
  · exact ival (2883076129/2621440000 : ℝ) (11532367/10485760 : ℝ) (7928266719/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov5 hρ hρr (by linarith) hc

theorem cov3 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720765127/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883076129/2621440000 : ℝ) with hb | hb
  · exact ival (720765127/655360000 : ℝ) (2883076129/2621440000 : ℝ) (396414117/131072000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov4 hρ hρr (by linarith) hc

theorem cov2 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2883044887/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720765127/655360000 : ℝ) with hb | hb
  · exact ival (2883044887/2621440000 : ℝ) (720765127/655360000 : ℝ) (7928297961/2621440000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov3 hρ hρr (by linarith) hc

theorem cov1 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441514633/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2883044887/2621440000 : ℝ) with hb | hb
  · exact ival (1441514633/1310720000 : ℝ) (2883044887/2621440000 : ℝ) (3964156791/1310720000 : ℝ) (563/512 : ℝ) (387/128 : ℝ) (59346877/625000000 : ℝ) (2212788857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov2 hρ hρr (by linarith) hc

theorem cov0 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576602729/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (724420441/655360000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441514633/1310720000 : ℝ) with hb | hb
  · exact ival (576602729/524288000 : ℝ) (1441514633/1310720000 : ℝ) (7928329203/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov1 hρ hρr (by linarith) hc

end L41

open L41

theorem solution : ∀ ρ r : ℝ, 1 < ρ → ρ < r → (576602729/524288000 : ℝ) ≤ ρ → ρ ≤ (724420441/655360000 : ℝ) →
    (4.1242 : ℝ) ≤ ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by
  intro ρ r hρ hρr ha hb
  have := cov0 hρ hρr ha hb
  have e : (4.1242 : ℝ) = 20621 / 5000 := by norm_num
  rw [e]; exact this
