-- Prove2me | solution 1 for ChoresWMMS.alpha_lower_piece_0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:44:26.664892+00:00
-- url     : https://prove2.me/submissions/3f826bce-fcfb-4107-938c-644e97d0705a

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


theorem lg0 : (0 : ℝ) ≤ Real.log (1 : ℝ) ∧ Real.log (1 : ℝ) ≤ (0 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have e : Real.log (1 : ℝ) = 0 * Real.log 2 := by
    rw [show (1 : ℝ) = (2:ℝ) ^ 0 by norm_num, Real.log_pow]; norm_num
  rw [e]; constructor <;> nlinarith

theorem lg1 : (19380233/1250000000 : ℝ) ≤ Real.log (65/64 : ℝ) ∧ Real.log (65/64 : ℝ) ≤ (77520933/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/65 : ℝ)) (by norm_num [abs_of_pos]) 5
  have h1 : Real.log (1 - (1/65 : ℝ)) = - Real.log (65/64 : ℝ) := by
    rw [show (1 : ℝ) - (1/65 : ℝ) = ((65/64 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg2 : (61543317/2000000000 : ℝ) ≤ Real.log (33/32 : ℝ) ∧ Real.log (33/32 : ℝ) ≤ (307716587/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/33 : ℝ)) (by norm_num [abs_of_pos]) 6
  have h1 : Real.log (1 - (1/33 : ℝ)) = - Real.log (33/32 : ℝ) := by
    rw [show (1 : ℝ) - (1/33 : ℝ) = ((33/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg3 : (458095359/10000000000 : ℝ) ≤ Real.log (67/64 : ℝ) ∧ Real.log (67/64 : ℝ) ≤ (458095361/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/67 : ℝ)) (by norm_num [abs_of_pos]) 7
  have h1 : Real.log (1 - (3/67 : ℝ)) = - Real.log (67/64 : ℝ) := by
    rw [show (1 : ℝ) - (3/67 : ℝ) = ((67/64 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg4 : (569413761/10000000000 : ℝ) ≤ Real.log (271/256 : ℝ) ∧ Real.log (271/256 : ℝ) ≤ (113882753/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (15/271 : ℝ)) (by norm_num [abs_of_pos]) 7
  have h1 : Real.log (1 - (15/271 : ℝ)) = - Real.log (271/256 : ℝ) := by
    rw [show (1 : ℝ) - (15/271 : ℝ) = ((271/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg5 : (578634601/10000000000 : ℝ) ≤ Real.log (1085/1024 : ℝ) ∧ Real.log (1085/1024 : ℝ) ≤ (115726921/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (61/1085 : ℝ)) (by norm_num [abs_of_pos]) 7
  have h1 : Real.log (1 - (61/1085 : ℝ)) = - Real.log (1085/1024 : ℝ) := by
    rw [show (1 : ℝ) - (61/1085 : ℝ) = ((1085/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg6 : (293923473/5000000000 : ℝ) ≤ Real.log (543/512 : ℝ) ∧ Real.log (543/512 : ℝ) ≤ (11756939/200000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (31/543 : ℝ)) (by norm_num [abs_of_pos]) 7
  have h1 : Real.log (1 - (31/543 : ℝ)) = - Real.log (543/512 : ℝ) := by
    rw [show (1 : ℝ) - (31/543 : ℝ) = ((543/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg7 : (149262703/2500000000 : ℝ) ≤ Real.log (1087/1024 : ℝ) ∧ Real.log (1087/1024 : ℝ) ≤ (597050817/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (63/1087 : ℝ)) (by norm_num [abs_of_pos]) 7
  have h1 : Real.log (1 - (63/1087 : ℝ)) = - Real.log (1087/1024 : ℝ) := by
    rw [show (1 : ℝ) - (63/1087 : ℝ) = ((1087/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg8 : (121249243/2000000000 : ℝ) ≤ Real.log (17/16 : ℝ) ∧ Real.log (17/16 : ℝ) ≤ (30312311/500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/17 : ℝ)) (by norm_num [abs_of_pos]) 7
  have h1 : Real.log (1 - (1/17 : ℝ)) = - Real.log (17/16 : ℝ) := by
    rw [show (1 : ℝ) - (1/17 : ℝ) = ((17/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg9 : (61543317/1000000000 : ℝ) ≤ Real.log (1089/1024 : ℝ) ∧ Real.log (1089/1024 : ℝ) ≤ (24617327/400000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (65/1089 : ℝ)) (by norm_num [abs_of_pos]) 7
  have h1 : Real.log (1 - (65/1089 : ℝ)) = - Real.log (1089/1024 : ℝ) := by
    rw [show (1 : ℝ) - (65/1089 : ℝ) = ((1089/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg10 : (624611693/10000000000 : ℝ) ≤ Real.log (545/512 : ℝ) ∧ Real.log (545/512 : ℝ) ≤ (312305849/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (33/545 : ℝ)) (by norm_num [abs_of_pos]) 7
  have h1 : Real.log (1 - (33/545 : ℝ)) = - Real.log (545/512 : ℝ) := by
    rw [show (1 : ℝ) - (33/545 : ℝ) = ((545/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg11 : (633781801/10000000000 : ℝ) ≤ Real.log (1091/1024 : ℝ) ∧ Real.log (1091/1024 : ℝ) ≤ (633781803/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (67/1091 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (67/1091 : ℝ)) = - Real.log (1091/1024 : ℝ) := by
    rw [show (1 : ℝ) - (67/1091 : ℝ) = ((1091/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg12 : (128588701/2000000000 : ℝ) ≤ Real.log (273/256 : ℝ) ∧ Real.log (273/256 : ℝ) ≤ (160735877/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (17/273 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (17/273 : ℝ)) = - Real.log (273/256 : ℝ) := by
    rw [show (1 : ℝ) - (17/273 : ℝ) = ((273/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg13 : (81512103/1250000000 : ℝ) ≤ Real.log (1093/1024 : ℝ) ∧ Real.log (1093/1024 : ℝ) ≤ (326048413/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (69/1093 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (69/1093 : ℝ)) = - Real.log (1093/1024 : ℝ) := by
    rw [show (1 : ℝ) - (69/1093 : ℝ) = ((1093/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg14 : (165310443/2500000000 : ℝ) ≤ Real.log (547/512 : ℝ) ∧ Real.log (547/512 : ℝ) ≤ (330620887/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (35/547 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (35/547 : ℝ)) = - Real.log (547/512 : ℝ) := by
    rw [show (1 : ℝ) - (35/547 : ℝ) = ((547/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg15 : (134075673/2000000000 : ℝ) ≤ Real.log (1095/1024 : ℝ) ∧ Real.log (1095/1024 : ℝ) ≤ (670378367/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (71/1095 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (71/1095 : ℝ)) = - Real.log (1095/1024 : ℝ) := by
    rw [show (1 : ℝ) - (71/1095 : ℝ) = ((1095/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg16 : (679506617/10000000000 : ℝ) ≤ Real.log (137/128 : ℝ) ∧ Real.log (137/128 : ℝ) ≤ (33975331/500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (9/137 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (9/137 : ℝ)) = - Real.log (137/128 : ℝ) := by
    rw [show (1 : ℝ) - (9/137 : ℝ) = ((137/128 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg17 : (137725309/2000000000 : ℝ) ≤ Real.log (1097/1024 : ℝ) ∧ Real.log (1097/1024 : ℝ) ≤ (172156637/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (73/1097 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (73/1097 : ℝ)) = - Real.log (1097/1024 : ℝ) := by
    rw [show (1 : ℝ) - (73/1097 : ℝ) = ((1097/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg18 : (697738163/10000000000 : ℝ) ≤ Real.log (549/512 : ℝ) ∧ Real.log (549/512 : ℝ) ≤ (139547633/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (37/549 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (37/549 : ℝ)) = - Real.log (549/512 : ℝ) := by
    rw [show (1 : ℝ) - (37/549 : ℝ) = ((549/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg19 : (353420743/5000000000 : ℝ) ≤ Real.log (1099/1024 : ℝ) ∧ Real.log (1099/1024 : ℝ) ≤ (706841489/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (75/1099 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (75/1099 : ℝ)) = - Real.log (1099/1024 : ℝ) := by
    rw [show (1 : ℝ) - (75/1099 : ℝ) = ((1099/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg20 : (71593653/1000000000 : ℝ) ≤ Real.log (275/256 : ℝ) ∧ Real.log (275/256 : ℝ) ≤ (715936533/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (19/275 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (19/275 : ℝ)) = - Real.log (275/256 : ℝ) := by
    rw [show (1 : ℝ) - (19/275 : ℝ) = ((275/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg21 : (725023309/10000000000 : ℝ) ≤ Real.log (1101/1024 : ℝ) ∧ Real.log (1101/1024 : ℝ) ≤ (45313957/625000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (77/1101 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (77/1101 : ℝ)) = - Real.log (1101/1024 : ℝ) := by
    rw [show (1 : ℝ) - (77/1101 : ℝ) = ((1101/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg22 : (734101839/10000000000 : ℝ) ≤ Real.log (551/512 : ℝ) ∧ Real.log (551/512 : ℝ) ≤ (367050921/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (39/551 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (39/551 : ℝ)) = - Real.log (551/512 : ℝ) := by
    rw [show (1 : ℝ) - (39/551 : ℝ) = ((551/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg23 : (371586067/5000000000 : ℝ) ≤ Real.log (1103/1024 : ℝ) ∧ Real.log (1103/1024 : ℝ) ≤ (371586069/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (79/1103 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (79/1103 : ℝ)) = - Real.log (1103/1024 : ℝ) := by
    rw [show (1 : ℝ) - (79/1103 : ℝ) = ((1103/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg24 : (75223421/1000000000 : ℝ) ≤ Real.log (69/64 : ℝ) ∧ Real.log (69/64 : ℝ) ≤ (752234213/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (5/69 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (5/69 : ℝ)) = - Real.log (69/64 : ℝ) := by
    rw [show (1 : ℝ) - (5/69 : ℝ) = ((69/64 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg25 : (761288081/10000000000 : ℝ) ≤ Real.log (1105/1024 : ℝ) ∧ Real.log (1105/1024 : ℝ) ≤ (152257617/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (81/1105 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (81/1105 : ℝ)) = - Real.log (1105/1024 : ℝ) := by
    rw [show (1 : ℝ) - (81/1105 : ℝ) = ((1105/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg26 : (770333763/10000000000 : ℝ) ≤ Real.log (553/512 : ℝ) ∧ Real.log (553/512 : ℝ) ≤ (385166883/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (41/553 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (41/553 : ℝ)) = - Real.log (553/512 : ℝ) := by
    rw [show (1 : ℝ) - (41/553 : ℝ) = ((553/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg27 : (779371269/10000000000 : ℝ) ≤ Real.log (1107/1024 : ℝ) ∧ Real.log (1107/1024 : ℝ) ≤ (97421409/1250000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (83/1107 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (83/1107 : ℝ)) = - Real.log (1107/1024 : ℝ) := by
    rw [show (1 : ℝ) - (83/1107 : ℝ) = ((1107/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg28 : (157680123/2000000000 : ℝ) ≤ Real.log (277/256 : ℝ) ∧ Real.log (277/256 : ℝ) ≤ (394200309/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (21/277 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (21/277 : ℝ)) = - Real.log (277/256 : ℝ) := by
    rw [show (1 : ℝ) - (21/277 : ℝ) = ((277/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg29 : (159484363/2000000000 : ℝ) ≤ Real.log (1109/1024 : ℝ) ∧ Real.log (1109/1024 : ℝ) ≤ (797421819/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (85/1109 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (85/1109 : ℝ)) = - Real.log (1109/1024 : ℝ) := by
    rw [show (1 : ℝ) - (85/1109 : ℝ) = ((1109/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg30 : (201608721/2500000000 : ℝ) ≤ Real.log (555/512 : ℝ) ∧ Real.log (555/512 : ℝ) ≤ (806434889/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (43/555 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (43/555 : ℝ)) = - Real.log (555/512 : ℝ) := by
    rw [show (1 : ℝ) - (43/555 : ℝ) = ((555/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg31 : (407719919/5000000000 : ℝ) ≤ Real.log (1111/1024 : ℝ) ∧ Real.log (1111/1024 : ℝ) ≤ (407719921/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (87/1111 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (87/1111 : ℝ)) = - Real.log (1111/1024 : ℝ) := by
    rw [show (1 : ℝ) - (87/1111 : ℝ) = ((1111/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg32 : (824436689/10000000000 : ℝ) ≤ Real.log (139/128 : ℝ) ∧ Real.log (139/128 : ℝ) ≤ (412218347/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (11/139 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (11/139 : ℝ)) = - Real.log (139/128 : ℝ) := by
    rw [show (1 : ℝ) - (11/139 : ℝ) = ((139/128 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg33 : (416712727/5000000000 : ℝ) ≤ Real.log (1113/1024 : ℝ) ∧ Real.log (1113/1024 : ℝ) ≤ (833425459/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (89/1113 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (89/1113 : ℝ)) = - Real.log (1113/1024 : ℝ) := by
    rw [show (1 : ℝ) - (89/1113 : ℝ) = ((1113/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg34 : (421203073/5000000000 : ℝ) ≤ Real.log (557/512 : ℝ) ∧ Real.log (557/512 : ℝ) ≤ (842406151/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (45/557 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (45/557 : ℝ)) = - Real.log (557/512 : ℝ) := by
    rw [show (1 : ℝ) - (45/557 : ℝ) = ((557/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg35 : (42568939/500000000 : ℝ) ≤ Real.log (1115/1024 : ℝ) ∧ Real.log (1115/1024 : ℝ) ≤ (170275757/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (91/1115 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (91/1115 : ℝ)) = - Real.log (1115/1024 : ℝ) := by
    rw [show (1 : ℝ) - (91/1115 : ℝ) = ((1115/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg36 : (86034337/1000000000 : ℝ) ≤ Real.log (279/256 : ℝ) ∧ Real.log (279/256 : ℝ) ≤ (53771461/625000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (23/279 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (23/279 : ℝ)) = - Real.log (279/256 : ℝ) := by
    rw [show (1 : ℝ) - (23/279 : ℝ) = ((279/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg37 : (869299933/10000000000 : ℝ) ≤ Real.log (1117/1024 : ℝ) ∧ Real.log (1117/1024 : ℝ) ≤ (173859987/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (93/1117 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (93/1117 : ℝ)) = - Real.log (1117/1024 : ℝ) := by
    rw [show (1 : ℝ) - (93/1117 : ℝ) = ((1117/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg38 : (878248479/10000000000 : ℝ) ≤ Real.log (559/512 : ℝ) ∧ Real.log (559/512 : ℝ) ≤ (439124241/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (47/559 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (47/559 : ℝ)) = - Real.log (559/512 : ℝ) := by
    rw [show (1 : ℝ) - (47/559 : ℝ) = ((559/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg39 : (35487561/400000000 : ℝ) ≤ Real.log (1119/1024 : ℝ) ∧ Real.log (1119/1024 : ℝ) ≤ (221797257/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (95/1119 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (95/1119 : ℝ)) = - Real.log (1119/1024 : ℝ) := by
    rw [show (1 : ℝ) - (95/1119 : ℝ) = ((1119/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg40 : (179224317/2000000000 : ℝ) ≤ Real.log (35/32 : ℝ) ∧ Real.log (35/32 : ℝ) ≤ (224030397/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/35 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (3/35 : ℝ)) = - Real.log (35/32 : ℝ) := by
    rw [show (1 : ℝ) - (3/35 : ℝ) = ((35/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg41 : (905046173/10000000000 : ℝ) ≤ Real.log (1121/1024 : ℝ) ∧ Real.log (1121/1024 : ℝ) ≤ (36201847/400000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (97/1121 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (97/1121 : ℝ)) = - Real.log (1121/1024 : ℝ) := by
    rw [show (1 : ℝ) - (97/1121 : ℝ) = ((1121/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg42 : (913962803/10000000000 : ℝ) ≤ Real.log (561/512 : ℝ) ∧ Real.log (561/512 : ℝ) ≤ (456981403/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (49/561 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (49/561 : ℝ)) = - Real.log (561/512 : ℝ) := by
    rw [show (1 : ℝ) - (49/561 : ℝ) = ((561/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg43 : (92287149/1000000000 : ℝ) ≤ Real.log (1123/1024 : ℝ) ∧ Real.log (1123/1024 : ℝ) ≤ (230717873/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (99/1123 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (99/1123 : ℝ)) = - Real.log (1123/1024 : ℝ) := by
    rw [show (1 : ℝ) - (99/1123 : ℝ) = ((1123/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg44 : (931772247/10000000000 : ℝ) ≤ Real.log (281/256 : ℝ) ∧ Real.log (281/256 : ℝ) ≤ (931772249/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (25/281 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (25/281 : ℝ)) = - Real.log (281/256 : ℝ) := by
    rw [show (1 : ℝ) - (25/281 : ℝ) = ((281/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg45 : (3674473/39062500 : ℝ) ≤ Real.log (1125/1024 : ℝ) ∧ Real.log (1125/1024 : ℝ) ≤ (940665091/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (101/1125 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (101/1125 : ℝ)) = - Real.log (1125/1024 : ℝ) := by
    rw [show (1 : ℝ) - (101/1125 : ℝ) = ((1125/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg46 : (949550029/10000000000 : ℝ) ≤ Real.log (563/512 : ℝ) ∧ Real.log (563/512 : ℝ) ≤ (59346877/625000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (51/563 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (51/563 : ℝ)) = - Real.log (563/512 : ℝ) := by
    rw [show (1 : ℝ) - (51/563 : ℝ) = ((563/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg47 : (11070402149/10000000000 : ℝ) ≤ Real.log (1549/512 : ℝ) ∧ Real.log (1549/512 : ℝ) ≤ (11070402157/10000000000 : ℝ) := by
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

theorem lg48 : (2769213961/2500000000 : ℝ) ≤ Real.log (775/256 : ℝ) ∧ Real.log (775/256 : ℝ) ≤ (2769213963/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (263/775 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (263/775 : ℝ)) = - Real.log (775/512 : ℝ) := by
    rw [show (1 : ℝ) - (263/775 : ℝ) = ((775/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (775/256 : ℝ) = 1 * Real.log 2 + Real.log (775/512 : ℝ) := by
    rw [show (775/256 : ℝ) = (2:ℝ) ^ 1 * (775/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg49 : (11083305377/10000000000 : ℝ) ≤ Real.log (1551/512 : ℝ) ∧ Real.log (1551/512 : ℝ) ≤ (2216661077/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (527/1551 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (527/1551 : ℝ)) = - Real.log (1551/1024 : ℝ) := by
    rw [show (1 : ℝ) - (527/1551 : ℝ) = ((1551/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1551/512 : ℝ) = 1 * Real.log 2 + Real.log (1551/1024 : ℝ) := by
    rw [show (1551/512 : ℝ) = (2:ℝ) ^ 1 * (1551/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg50 : (346554711/312500000 : ℝ) ≤ Real.log (97/32 : ℝ) ∧ Real.log (97/32 : ℝ) ≤ (11089750761/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (33/97 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (33/97 : ℝ)) = - Real.log (97/64 : ℝ) := by
    rw [show (1 : ℝ) - (33/97 : ℝ) = ((97/64 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (97/32 : ℝ) = 1 * Real.log 2 + Real.log (97/64 : ℝ) := by
    rw [show (97/32 : ℝ) = (2:ℝ) ^ 1 * (97/64 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg51 : (1387023997/1250000000 : ℝ) ≤ Real.log (1553/512 : ℝ) ∧ Real.log (1553/512 : ℝ) ≤ (2219238397/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (529/1553 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (529/1553 : ℝ)) = - Real.log (1553/1024 : ℝ) := by
    rw [show (1 : ℝ) - (529/1553 : ℝ) = ((1553/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1553/512 : ℝ) = 1 * Real.log 2 + Real.log (1553/1024 : ℝ) := by
    rw [show (1553/512 : ℝ) = (2:ℝ) ^ 1 * (1553/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg52 : (5551314527/5000000000 : ℝ) ≤ Real.log (777/256 : ℝ) ∧ Real.log (777/256 : ℝ) ≤ (11102629063/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (265/777 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (265/777 : ℝ)) = - Real.log (777/512 : ℝ) := by
    rw [show (1 : ℝ) - (265/777 : ℝ) = ((777/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (777/256 : ℝ) = 1 * Real.log 2 + Real.log (777/512 : ℝ) := by
    rw [show (777/256 : ℝ) = (2:ℝ) ^ 1 * (777/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg53 : (11109061991/10000000000 : ℝ) ≤ Real.log (1555/512 : ℝ) ∧ Real.log (1555/512 : ℝ) ≤ (11109061999/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (531/1555 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (531/1555 : ℝ)) = - Real.log (1555/1024 : ℝ) := by
    rw [show (1 : ℝ) - (531/1555 : ℝ) = ((1555/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1555/512 : ℝ) = 1 * Real.log 2 + Real.log (1555/1024 : ℝ) := by
    rw [show (1555/512 : ℝ) = (2:ℝ) ^ 1 * (1555/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg54 : (1389436349/1250000000 : ℝ) ≤ Real.log (389/128 : ℝ) ∧ Real.log (389/128 : ℝ) ≤ (11115490801/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (133/389 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (133/389 : ℝ)) = - Real.log (389/256 : ℝ) := by
    rw [show (1 : ℝ) - (133/389 : ℝ) = ((389/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (389/128 : ℝ) = 1 * Real.log 2 + Real.log (389/256 : ℝ) := by
    rw [show (389/128 : ℝ) = (2:ℝ) ^ 1 * (389/256 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg55 : (11121915463/10000000000 : ℝ) ≤ Real.log (1557/512 : ℝ) ∧ Real.log (1557/512 : ℝ) ≤ (695119717/625000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (533/1557 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (533/1557 : ℝ)) = - Real.log (1557/1024 : ℝ) := by
    rw [show (1 : ℝ) - (533/1557 : ℝ) = ((1557/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1557/512 : ℝ) = 1 * Real.log 2 + Real.log (1557/1024 : ℝ) := by
    rw [show (1557/512 : ℝ) = (2:ℝ) ^ 1 * (1557/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg56 : (11128336009/10000000000 : ℝ) ≤ Real.log (779/256 : ℝ) ∧ Real.log (779/256 : ℝ) ≤ (5564168009/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (267/779 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (267/779 : ℝ)) = - Real.log (779/512 : ℝ) := by
    rw [show (1 : ℝ) - (267/779 : ℝ) = ((779/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (779/256 : ℝ) = 1 * Real.log 2 + Real.log (779/512 : ℝ) := by
    rw [show (779/256 : ℝ) = (2:ℝ) ^ 1 * (779/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg57 : (2226950487/2000000000 : ℝ) ≤ Real.log (1559/512 : ℝ) ∧ Real.log (1559/512 : ℝ) ≤ (2783688111/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (535/1559 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (535/1559 : ℝ)) = - Real.log (1559/1024 : ℝ) := by
    rw [show (1 : ℝ) - (535/1559 : ℝ) = ((1559/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1559/512 : ℝ) = 1 * Real.log 2 + Real.log (1559/1024 : ℝ) := by
    rw [show (1559/512 : ℝ) = (2:ℝ) ^ 1 * (1559/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg58 : (11141164747/10000000000 : ℝ) ≤ Real.log (195/64 : ℝ) ∧ Real.log (195/64 : ℝ) ≤ (2785291189/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (67/195 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (67/195 : ℝ)) = - Real.log (195/128 : ℝ) := by
    rw [show (1 : ℝ) - (67/195 : ℝ) = ((195/128 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (195/64 : ℝ) = 1 * Real.log 2 + Real.log (195/128 : ℝ) := by
    rw [show (195/64 : ℝ) = (2:ℝ) ^ 1 * (195/128 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg59 : (222951459/200000000 : ℝ) ≤ Real.log (1561/512 : ℝ) ∧ Real.log (1561/512 : ℝ) ≤ (11147572959/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (537/1561 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (537/1561 : ℝ)) = - Real.log (1561/1024 : ℝ) := by
    rw [show (1 : ℝ) - (537/1561 : ℝ) = ((1561/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1561/512 : ℝ) = 1 * Real.log 2 + Real.log (1561/1024 : ℝ) := by
    rw [show (1561/512 : ℝ) = (2:ℝ) ^ 1 * (1561/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg60 : (1394247131/1250000000 : ℝ) ≤ Real.log (781/256 : ℝ) ∧ Real.log (781/256 : ℝ) ≤ (11153977057/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (269/781 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (269/781 : ℝ)) = - Real.log (781/512 : ℝ) := by
    rw [show (1 : ℝ) - (269/781 : ℝ) = ((781/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (781/256 : ℝ) = 1 * Real.log 2 + Real.log (781/512 : ℝ) := by
    rw [show (781/256 : ℝ) = (2:ℝ) ^ 1 * (781/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg61 : (11160377049/10000000000 : ℝ) ≤ Real.log (1563/512 : ℝ) ∧ Real.log (1563/512 : ℝ) ≤ (5580188529/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (539/1563 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (539/1563 : ℝ)) = - Real.log (1563/1024 : ℝ) := by
    rw [show (1 : ℝ) - (539/1563 : ℝ) = ((1563/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1563/512 : ℝ) = 1 * Real.log 2 + Real.log (1563/1024 : ℝ) := by
    rw [show (1563/512 : ℝ) = (2:ℝ) ^ 1 * (1563/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg62 : (2233354591/2000000000 : ℝ) ≤ Real.log (391/128 : ℝ) ∧ Real.log (391/128 : ℝ) ≤ (2233354593/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (135/391 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (135/391 : ℝ)) = - Real.log (391/256 : ℝ) := by
    rw [show (1 : ℝ) - (135/391 : ℝ) = ((391/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (391/128 : ℝ) = 1 * Real.log 2 + Real.log (391/256 : ℝ) := by
    rw [show (391/128 : ℝ) = (2:ℝ) ^ 1 * (391/256 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg63 : (5586582387/5000000000 : ℝ) ≤ Real.log (1565/512 : ℝ) ∧ Real.log (1565/512 : ℝ) ≤ (11173164783/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (541/1565 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (541/1565 : ℝ)) = - Real.log (1565/1024 : ℝ) := by
    rw [show (1 : ℝ) - (541/1565 : ℝ) = ((1565/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1565/512 : ℝ) = 1 * Real.log 2 + Real.log (1565/1024 : ℝ) := by
    rw [show (1565/512 : ℝ) = (2:ℝ) ^ 1 * (1565/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg64 : (1117955251/1000000000 : ℝ) ≤ Real.log (783/256 : ℝ) ∧ Real.log (783/256 : ℝ) ≤ (11179552519/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (271/783 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (271/783 : ℝ)) = - Real.log (783/512 : ℝ) := by
    rw [show (1 : ℝ) - (271/783 : ℝ) = ((783/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (783/256 : ℝ) = 1 * Real.log 2 + Real.log (783/512 : ℝ) := by
    rw [show (783/256 : ℝ) = (2:ℝ) ^ 1 * (783/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg65 : (1398242021/1250000000 : ℝ) ≤ Real.log (1567/512 : ℝ) ∧ Real.log (1567/512 : ℝ) ≤ (11185936177/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (543/1567 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (543/1567 : ℝ)) = - Real.log (1567/1024 : ℝ) := by
    rw [show (1 : ℝ) - (543/1567 : ℝ) = ((1567/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1567/512 : ℝ) = 1 * Real.log 2 + Real.log (1567/1024 : ℝ) := by
    rw [show (1567/512 : ℝ) = (2:ℝ) ^ 1 * (1567/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg66 : (11192315753/10000000000 : ℝ) ≤ Real.log (49/16 : ℝ) ∧ Real.log (49/16 : ℝ) ≤ (11192315763/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (17/49 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (17/49 : ℝ)) = - Real.log (49/32 : ℝ) := by
    rw [show (1 : ℝ) - (17/49 : ℝ) = ((49/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (49/16 : ℝ) = 1 * Real.log 2 + Real.log (49/32 : ℝ) := by
    rw [show (49/16 : ℝ) = (2:ℝ) ^ 1 * (49/32 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg67 : (1399836409/1250000000 : ℝ) ≤ Real.log (1569/512 : ℝ) ∧ Real.log (1569/512 : ℝ) ≤ (11198691281/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (545/1569 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (545/1569 : ℝ)) = - Real.log (1569/1024 : ℝ) := by
    rw [show (1 : ℝ) - (545/1569 : ℝ) = ((1569/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1569/512 : ℝ) = 1 * Real.log 2 + Real.log (1569/1024 : ℝ) := by
    rw [show (1569/512 : ℝ) = (2:ℝ) ^ 1 * (1569/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg68 : (1400632841/1250000000 : ℝ) ≤ Real.log (785/256 : ℝ) ∧ Real.log (785/256 : ℝ) ≤ (11205062737/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (273/785 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (273/785 : ℝ)) = - Real.log (785/512 : ℝ) := by
    rw [show (1 : ℝ) - (273/785 : ℝ) = ((785/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (785/256 : ℝ) = 1 * Real.log 2 + Real.log (785/512 : ℝ) := by
    rw [show (785/256 : ℝ) = (2:ℝ) ^ 1 * (785/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg69 : (11211430127/10000000000 : ℝ) ≤ Real.log (1571/512 : ℝ) ∧ Real.log (1571/512 : ℝ) ≤ (1401428767/1250000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (547/1571 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (547/1571 : ℝ)) = - Real.log (1571/1024 : ℝ) := by
    rw [show (1 : ℝ) - (547/1571 : ℝ) = ((1571/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1571/512 : ℝ) = 1 * Real.log 2 + Real.log (1571/1024 : ℝ) := by
    rw [show (1571/512 : ℝ) = (2:ℝ) ^ 1 * (1571/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg70 : (5608896737/5000000000 : ℝ) ≤ Real.log (393/128 : ℝ) ∧ Real.log (393/128 : ℝ) ≤ (2804448371/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (137/393 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (137/393 : ℝ)) = - Real.log (393/256 : ℝ) := by
    rw [show (1 : ℝ) - (137/393 : ℝ) = ((393/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (393/128 : ℝ) = 1 * Real.log 2 + Real.log (393/256 : ℝ) := by
    rw [show (393/128 : ℝ) = (2:ℝ) ^ 1 * (393/256 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg71 : (448966111/400000000 : ℝ) ≤ Real.log (1573/512 : ℝ) ∧ Real.log (1573/512 : ℝ) ≤ (701509549/625000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (549/1573 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (549/1573 : ℝ)) = - Real.log (1573/1024 : ℝ) := by
    rw [show (1 : ℝ) - (549/1573 : ℝ) = ((1573/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1573/512 : ℝ) = 1 * Real.log 2 + Real.log (1573/1024 : ℝ) := by
    rw [show (1573/512 : ℝ) = (2:ℝ) ^ 1 * (1573/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg72 : (5615254017/5000000000 : ℝ) ≤ Real.log (787/256 : ℝ) ∧ Real.log (787/256 : ℝ) ≤ (2807627011/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (275/787 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (275/787 : ℝ)) = - Real.log (787/512 : ℝ) := by
    rw [show (1 : ℝ) - (275/787 : ℝ) = ((787/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (787/256 : ℝ) = 1 * Real.log 2 + Real.log (787/512 : ℝ) := by
    rw [show (787/256 : ℝ) = (2:ℝ) ^ 1 * (787/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg73 : (11236859257/10000000000 : ℝ) ≤ Real.log (1575/512 : ℝ) ∧ Real.log (1575/512 : ℝ) ≤ (5618429633/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (551/1575 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (551/1575 : ℝ)) = - Real.log (1575/1024 : ℝ) := by
    rw [show (1 : ℝ) - (551/1575 : ℝ) = ((1575/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1575/512 : ℝ) = 1 * Real.log 2 + Real.log (1575/1024 : ℝ) := by
    rw [show (1575/512 : ℝ) = (2:ℝ) ^ 1 * (1575/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg74 : (702700403/625000000 : ℝ) ≤ Real.log (197/64 : ℝ) ∧ Real.log (197/64 : ℝ) ≤ (5621603229/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (69/197 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (69/197 : ℝ)) = - Real.log (197/128 : ℝ) := by
    rw [show (1 : ℝ) - (69/197 : ℝ) = ((197/128 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (197/64 : ℝ) = 1 * Real.log 2 + Real.log (197/128 : ℝ) := by
    rw [show (197/64 : ℝ) = (2:ℝ) ^ 1 * (197/128 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg75 : (5624774807/5000000000 : ℝ) ≤ Real.log (1577/512 : ℝ) ∧ Real.log (1577/512 : ℝ) ≤ (1406193703/1250000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (553/1577 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (553/1577 : ℝ)) = - Real.log (1577/1024 : ℝ) := by
    rw [show (1 : ℝ) - (553/1577 : ℝ) = ((1577/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1577/512 : ℝ) = 1 * Real.log 2 + Real.log (1577/1024 : ℝ) := by
    rw [show (1577/512 : ℝ) = (2:ℝ) ^ 1 * (1577/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg76 : (5627944379/5000000000 : ℝ) ≤ Real.log (789/256 : ℝ) ∧ Real.log (789/256 : ℝ) ≤ (87936631/78125000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (277/789 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (277/789 : ℝ)) = - Real.log (789/512 : ℝ) := by
    rw [show (1 : ℝ) - (277/789 : ℝ) = ((789/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (789/256 : ℝ) = 1 * Real.log 2 + Real.log (789/512 : ℝ) := by
    rw [show (789/256 : ℝ) = (2:ℝ) ^ 1 * (789/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg77 : (5631111943/5000000000 : ℝ) ≤ Real.log (1579/512 : ℝ) ∧ Real.log (1579/512 : ℝ) ≤ (11262223897/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (555/1579 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (555/1579 : ℝ)) = - Real.log (1579/1024 : ℝ) := by
    rw [show (1 : ℝ) - (555/1579 : ℝ) = ((1579/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1579/512 : ℝ) = 1 * Real.log 2 + Real.log (1579/1024 : ℝ) := by
    rw [show (1579/512 : ℝ) = (2:ℝ) ^ 1 * (1579/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg78 : (2817138751/2500000000 : ℝ) ≤ Real.log (395/128 : ℝ) ∧ Real.log (395/128 : ℝ) ≤ (5634277507/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (139/395 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (139/395 : ℝ)) = - Real.log (395/256 : ℝ) := by
    rw [show (1 : ℝ) - (139/395 : ℝ) = ((395/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (395/128 : ℝ) = 1 * Real.log 2 + Real.log (395/256 : ℝ) := by
    rw [show (395/128 : ℝ) = (2:ℝ) ^ 1 * (395/256 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg79 : (2818720529/2500000000 : ℝ) ≤ Real.log (1581/512 : ℝ) ∧ Real.log (1581/512 : ℝ) ≤ (5637441063/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (557/1581 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (557/1581 : ℝ)) = - Real.log (1581/1024 : ℝ) := by
    rw [show (1 : ℝ) - (557/1581 : ℝ) = ((1581/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1581/512 : ℝ) = 1 * Real.log 2 + Real.log (1581/1024 : ℝ) := by
    rw [show (1581/512 : ℝ) = (2:ℝ) ^ 1 * (1581/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg80 : (11281205227/10000000000 : ℝ) ≤ Real.log (791/256 : ℝ) ∧ Real.log (791/256 : ℝ) ≤ (11281205237/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (279/791 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (279/791 : ℝ)) = - Real.log (791/512 : ℝ) := by
    rw [show (1 : ℝ) - (279/791 : ℝ) = ((791/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (791/256 : ℝ) = 1 * Real.log 2 + Real.log (791/512 : ℝ) := by
    rw [show (791/256 : ℝ) = (2:ℝ) ^ 1 * (791/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg81 : (5643762171/5000000000 : ℝ) ≤ Real.log (1583/512 : ℝ) ∧ Real.log (1583/512 : ℝ) ≤ (11287524353/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (559/1583 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (559/1583 : ℝ)) = - Real.log (1583/1024 : ℝ) := by
    rw [show (1 : ℝ) - (559/1583 : ℝ) = ((1583/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1583/512 : ℝ) = 1 * Real.log 2 + Real.log (1583/1024 : ℝ) := by
    rw [show (1583/512 : ℝ) = (2:ℝ) ^ 1 * (1583/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg82 : (11293839467/10000000000 : ℝ) ≤ Real.log (99/32 : ℝ) ∧ Real.log (99/32 : ℝ) ≤ (5646919739/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (35/99 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (35/99 : ℝ)) = - Real.log (99/64 : ℝ) := by
    rw [show (1 : ℝ) - (35/99 : ℝ) = ((99/64 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (99/32 : ℝ) = 1 * Real.log 2 + Real.log (99/64 : ℝ) := by
    rw [show (99/32 : ℝ) = (2:ℝ) ^ 1 * (99/64 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg83 : (11300150607/10000000000 : ℝ) ≤ Real.log (1585/512 : ℝ) ∧ Real.log (1585/512 : ℝ) ≤ (11300150617/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (561/1585 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (561/1585 : ℝ)) = - Real.log (1585/1024 : ℝ) := by
    rw [show (1 : ℝ) - (561/1585 : ℝ) = ((1585/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1585/512 : ℝ) = 1 * Real.log 2 + Real.log (1585/1024 : ℝ) := by
    rw [show (1585/512 : ℝ) = (2:ℝ) ^ 1 * (1585/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg84 : (2261291553/2000000000 : ℝ) ≤ Real.log (793/256 : ℝ) ∧ Real.log (793/256 : ℝ) ≤ (706653611/625000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (281/793 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (281/793 : ℝ)) = - Real.log (793/512 : ℝ) := by
    rw [show (1 : ℝ) - (281/793 : ℝ) = ((793/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (793/256 : ℝ) = 1 * Real.log 2 + Real.log (793/512 : ℝ) := by
    rw [show (793/256 : ℝ) = (2:ℝ) ^ 1 * (793/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg85 : (11312760949/10000000000 : ℝ) ≤ Real.log (1587/512 : ℝ) ∧ Real.log (1587/512 : ℝ) ≤ (17676189/15625000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (563/1587 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (563/1587 : ℝ)) = - Real.log (1587/1024 : ℝ) := by
    rw [show (1 : ℝ) - (563/1587 : ℝ) = ((1587/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1587/512 : ℝ) = 1 * Real.log 2 + Real.log (1587/1024 : ℝ) := by
    rw [show (1587/512 : ℝ) = (2:ℝ) ^ 1 * (1587/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg86 : (11319060161/10000000000 : ℝ) ≤ Real.log (397/128 : ℝ) ∧ Real.log (397/128 : ℝ) ≤ (2829765043/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (141/397 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (141/397 : ℝ)) = - Real.log (397/256 : ℝ) := by
    rw [show (1 : ℝ) - (141/397 : ℝ) = ((397/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (397/128 : ℝ) = 1 * Real.log 2 + Real.log (397/256 : ℝ) := by
    rw [show (397/128 : ℝ) = (2:ℝ) ^ 1 * (397/256 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg87 : (1132535541/1000000000 : ℝ) ≤ Real.log (1589/512 : ℝ) ∧ Real.log (1589/512 : ℝ) ≤ (11325355419/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (565/1589 : ℝ)) (by norm_num [abs_of_pos]) 22
  have h1 : Real.log (1 - (565/1589 : ℝ)) = - Real.log (1589/1024 : ℝ) := by
    rw [show (1 : ℝ) - (565/1589 : ℝ) = ((1589/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1589/512 : ℝ) = 1 * Real.log 2 + Real.log (1589/1024 : ℝ) := by
    rw [show (1589/512 : ℝ) = (2:ℝ) ^ 1 * (1589/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg88 : (11331646697/10000000000 : ℝ) ≤ Real.log (795/256 : ℝ) ∧ Real.log (795/256 : ℝ) ≤ (2266329341/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (283/795 : ℝ)) (by norm_num [abs_of_pos]) 22
  have h1 : Real.log (1 - (283/795 : ℝ)) = - Real.log (795/512 : ℝ) := by
    rw [show (1 : ℝ) - (283/795 : ℝ) = ((795/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (795/256 : ℝ) = 1 * Real.log 2 + Real.log (795/512 : ℝ) := by
    rw [show (795/256 : ℝ) = (2:ℝ) ^ 1 * (795/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg89 : (2834483507/2500000000 : ℝ) ≤ Real.log (1591/512 : ℝ) ∧ Real.log (1591/512 : ℝ) ≤ (11337934037/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (567/1591 : ℝ)) (by norm_num [abs_of_pos]) 22
  have h1 : Real.log (1 - (567/1591 : ℝ)) = - Real.log (1591/1024 : ℝ) := by
    rw [show (1 : ℝ) - (567/1591 : ℝ) = ((1591/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1591/512 : ℝ) = 1 * Real.log 2 + Real.log (1591/1024 : ℝ) := by
    rw [show (1591/512 : ℝ) = (2:ℝ) ^ 1 * (1591/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg90 : (11344217409/10000000000 : ℝ) ≤ Real.log (199/64 : ℝ) ∧ Real.log (199/64 : ℝ) ≤ (11344217417/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (71/199 : ℝ)) (by norm_num [abs_of_pos]) 22
  have h1 : Real.log (1 - (71/199 : ℝ)) = - Real.log (199/128 : ℝ) := by
    rw [show (1 : ℝ) - (71/199 : ℝ) = ((199/128 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (199/64 : ℝ) = 1 * Real.log 2 + Real.log (199/128 : ℝ) := by
    rw [show (199/64 : ℝ) = (2:ℝ) ^ 1 * (199/128 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg91 : (2837624211/2500000000 : ℝ) ≤ Real.log (1593/512 : ℝ) ∧ Real.log (1593/512 : ℝ) ≤ (2837624213/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (569/1593 : ℝ)) (by norm_num [abs_of_pos]) 22
  have h1 : Real.log (1 - (569/1593 : ℝ)) = - Real.log (1593/1024 : ℝ) := by
    rw [show (1 : ℝ) - (569/1593 : ℝ) = ((1593/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1593/512 : ℝ) = 1 * Real.log 2 + Real.log (1593/1024 : ℝ) := by
    rw [show (1593/512 : ℝ) = (2:ℝ) ^ 1 * (1593/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg92 : (5678386169/5000000000 : ℝ) ≤ Real.log (797/256 : ℝ) ∧ Real.log (797/256 : ℝ) ≤ (11356772347/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (285/797 : ℝ)) (by norm_num [abs_of_pos]) 22
  have h1 : Real.log (1 - (285/797 : ℝ)) = - Real.log (797/512 : ℝ) := by
    rw [show (1 : ℝ) - (285/797 : ℝ) = ((797/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (797/256 : ℝ) = 1 * Real.log 2 + Real.log (797/512 : ℝ) := by
    rw [show (797/256 : ℝ) = (2:ℝ) ^ 1 * (797/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg93 : (11363043897/10000000000 : ℝ) ≤ Real.log (1595/512 : ℝ) ∧ Real.log (1595/512 : ℝ) ≤ (5681521953/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (571/1595 : ℝ)) (by norm_num [abs_of_pos]) 22
  have h1 : Real.log (1 - (571/1595 : ℝ)) = - Real.log (1595/1024 : ℝ) := by
    rw [show (1 : ℝ) - (571/1595 : ℝ) = ((1595/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1595/512 : ℝ) = 1 * Real.log 2 + Real.log (1595/1024 : ℝ) := by
    rw [show (1595/512 : ℝ) = (2:ℝ) ^ 1 * (1595/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg94 : (454772461/400000000 : ℝ) ≤ Real.log (399/128 : ℝ) ∧ Real.log (399/128 : ℝ) ≤ (11369311533/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (143/399 : ℝ)) (by norm_num [abs_of_pos]) 22
  have h1 : Real.log (1 - (143/399 : ℝ)) = - Real.log (399/256 : ℝ) := by
    rw [show (1 : ℝ) - (143/399 : ℝ) = ((399/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (399/128 : ℝ) = 1 * Real.log 2 + Real.log (399/256 : ℝ) := by
    rw [show (399/128 : ℝ) = (2:ℝ) ^ 1 * (399/256 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg95 : (44460293/39062500 : ℝ) ≤ Real.log (799/256 : ℝ) ∧ Real.log (799/256 : ℝ) ≤ (11381835017/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (287/799 : ℝ)) (by norm_num [abs_of_pos]) 22
  have h1 : Real.log (1 - (287/799 : ℝ)) = - Real.log (799/512 : ℝ) := by
    rw [show (1 : ℝ) - (287/799 : ℝ) = ((799/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (799/256 : ℝ) = 1 * Real.log 2 + Real.log (799/512 : ℝ) := by
    rw [show (799/256 : ℝ) = (2:ℝ) ^ 1 * (799/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg96 : (11394342827/10000000000 : ℝ) ≤ Real.log (25/8 : ℝ) ∧ Real.log (25/8 : ℝ) ≤ (2848585709/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (9/25 : ℝ)) (by norm_num [abs_of_pos]) 22
  have h1 : Real.log (1 - (9/25 : ℝ)) = - Real.log (25/16 : ℝ) := by
    rw [show (1 : ℝ) - (9/25 : ℝ) = ((25/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (25/8 : ℝ) = 1 * Real.log 2 + Real.log (25/16 : ℝ) := by
    rw [show (25/8 : ℝ) = (2:ℝ) ^ 1 * (25/16 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem cov938 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360374753/327680000 : ℝ) ≤ ρ) (hb : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r :=
  ival (360374753/327680000 : ℝ) (576602729/524288000 : ℝ) (991043103/327680000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)

theorem cov937 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882982403/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360374753/327680000 : ℝ) with hb | hb
  · exact ival (2882982403/2621440000 : ℝ) (360374753/327680000 : ℝ) (1585672089/524288000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov938 hρ hρr (by linarith) hc

theorem cov936 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441483391/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882982403/2621440000 : ℝ) with hb | hb
  · exact ival (1441483391/1310720000 : ℝ) (2882982403/2621440000 : ℝ) (3964188033/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov937 hρ hρr (by linarith) hc

theorem cov935 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882951161/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441483391/1310720000 : ℝ) with hb | hb
  · exact ival (2882951161/2621440000 : ℝ) (1441483391/1310720000 : ℝ) (7928391687/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov936 hρ hρr (by linarith) hc

theorem cov934 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144146777/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882951161/2621440000 : ℝ) with hb | hb
  · exact ival (144146777/131072000 : ℝ) (2882951161/2621440000 : ℝ) (1982101827/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov935 hρ hρr (by linarith) hc

theorem cov933 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882919919/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144146777/131072000 : ℝ) with hb | hb
  · exact ival (2882919919/2621440000 : ℝ) (144146777/131072000 : ℝ) (7928422929/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov934 hρ hρr (by linarith) hc

theorem cov932 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441452149/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882919919/2621440000 : ℝ) with hb | hb
  · exact ival (1441452149/1310720000 : ℝ) (2882919919/2621440000 : ℝ) (158568771/52428800 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov933 hρ hρr (by linarith) hc

theorem cov931 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882888677/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441452149/1310720000 : ℝ) with hb | hb
  · exact ival (2882888677/2621440000 : ℝ) (1441452149/1310720000 : ℝ) (7928454171/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov932 hρ hρr (by linarith) hc

theorem cov930 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90089783/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882888677/2621440000 : ℝ) with hb | hb
  · exact ival (90089783/81920000 : ℝ) (2882888677/2621440000 : ℝ) (247764681/81920000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov931 hρ hρr (by linarith) hc

theorem cov929 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576571487/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90089783/81920000 : ℝ) with hb | hb
  · exact ival (576571487/524288000 : ℝ) (90089783/81920000 : ℝ) (7928485413/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov930 hρ hρr (by linarith) hc

theorem cov928 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441420907/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576571487/524288000 : ℝ) with hb | hb
  · exact ival (1441420907/1310720000 : ℝ) (576571487/524288000 : ℝ) (3964250517/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov929 hρ hρr (by linarith) hc

theorem cov927 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882826193/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441420907/1310720000 : ℝ) with hb | hb
  · exact ival (2882826193/2621440000 : ℝ) (1441420907/1310720000 : ℝ) (1585703331/524288000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov928 hρ hρr (by linarith) hc

theorem cov926 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720702643/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882826193/2621440000 : ℝ) with hb | hb
  · exact ival (720702643/655360000 : ℝ) (2882826193/2621440000 : ℝ) (1982133069/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov927 hρ hρr (by linarith) hc

theorem cov925 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882794951/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720702643/655360000 : ℝ) with hb | hb
  · exact ival (2882794951/2621440000 : ℝ) (720702643/655360000 : ℝ) (7928547897/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov926 hρ hρr (by linarith) hc

theorem cov924 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288277933/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882794951/2621440000 : ℝ) with hb | hb
  · exact ival (288277933/262144000 : ℝ) (2882794951/2621440000 : ℝ) (3964281759/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov925 hρ hρr (by linarith) hc

theorem cov923 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882763709/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288277933/262144000 : ℝ) with hb | hb
  · exact ival (2882763709/2621440000 : ℝ) (288277933/262144000 : ℝ) (7928579139/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov924 hρ hρr (by linarith) hc

theorem cov922 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360343511/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882763709/2621440000 : ℝ) with hb | hb
  · exact ival (360343511/327680000 : ℝ) (2882763709/2621440000 : ℝ) (198214869/65536000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov923 hρ hρr (by linarith) hc

theorem cov921 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882732467/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360343511/327680000 : ℝ) with hb | hb
  · exact ival (2882732467/2621440000 : ℝ) (360343511/327680000 : ℝ) (7928610381/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov922 hρ hρr (by linarith) hc

theorem cov920 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441358423/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882732467/2621440000 : ℝ) with hb | hb
  · exact ival (1441358423/1310720000 : ℝ) (2882732467/2621440000 : ℝ) (3964313001/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov921 hρ hρr (by linarith) hc

theorem cov919 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115308049/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441358423/1310720000 : ℝ) with hb | hb
  · exact ival (115308049/104857600 : ℝ) (1441358423/1310720000 : ℝ) (7928641623/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov920 hρ hρr (by linarith) hc

theorem cov918 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720671401/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115308049/104857600 : ℝ) with hb | hb
  · exact ival (720671401/655360000 : ℝ) (115308049/104857600 : ℝ) (1982164311/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov919 hρ hρr (by linarith) hc

theorem cov917 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882669983/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720671401/655360000 : ℝ) with hb | hb
  · exact ival (2882669983/2621440000 : ℝ) (720671401/655360000 : ℝ) (1585734573/524288000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov918 hρ hρr (by linarith) hc

theorem cov916 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441327181/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882669983/2621440000 : ℝ) with hb | hb
  · exact ival (1441327181/1310720000 : ℝ) (2882669983/2621440000 : ℝ) (3964344243/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov917 hρ hρr (by linarith) hc

theorem cov915 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882638741/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441327181/1310720000 : ℝ) with hb | hb
  · exact ival (2882638741/2621440000 : ℝ) (1441327181/1310720000 : ℝ) (7928704107/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov916 hρ hρr (by linarith) hc

theorem cov914 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36032789/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882638741/2621440000 : ℝ) with hb | hb
  · exact ival (36032789/32768000 : ℝ) (2882638741/2621440000 : ℝ) (495544983/163840000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov915 hρ hρr (by linarith) hc

theorem cov913 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882607499/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36032789/32768000 : ℝ) with hb | hb
  · exact ival (2882607499/2621440000 : ℝ) (36032789/32768000 : ℝ) (7928735349/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov914 hρ hρr (by linarith) hc

theorem cov912 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441295939/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882607499/2621440000 : ℝ) with hb | hb
  · exact ival (1441295939/1310720000 : ℝ) (2882607499/2621440000 : ℝ) (792875097/262144000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov913 hρ hρr (by linarith) hc

theorem cov911 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882576257/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441295939/1310720000 : ℝ) with hb | hb
  · exact ival (2882576257/2621440000 : ℝ) (1441295939/1310720000 : ℝ) (7928766591/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov912 hρ hρr (by linarith) hc

theorem cov910 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720640159/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882576257/2621440000 : ℝ) with hb | hb
  · exact ival (720640159/655360000 : ℝ) (2882576257/2621440000 : ℝ) (1982195553/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov911 hρ hρr (by linarith) hc

theorem cov909 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576509003/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720640159/655360000 : ℝ) with hb | hb
  · exact ival (576509003/524288000 : ℝ) (720640159/655360000 : ℝ) (7928797833/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov910 hρ hρr (by linarith) hc

theorem cov908 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441264697/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576509003/524288000 : ℝ) with hb | hb
  · exact ival (1441264697/1310720000 : ℝ) (576509003/524288000 : ℝ) (3964406727/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov909 hρ hρr (by linarith) hc

theorem cov907 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882513773/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441264697/1310720000 : ℝ) with hb | hb
  · exact ival (2882513773/2621440000 : ℝ) (1441264697/1310720000 : ℝ) (317153163/104857600 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov908 hρ hρr (by linarith) hc

theorem cov906 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360312269/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882513773/2621440000 : ℝ) with hb | hb
  · exact ival (360312269/327680000 : ℝ) (2882513773/2621440000 : ℝ) (991105587/327680000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov907 hρ hρr (by linarith) hc

theorem cov905 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882482531/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360312269/327680000 : ℝ) with hb | hb
  · exact ival (2882482531/2621440000 : ℝ) (360312269/327680000 : ℝ) (7928860317/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov906 hρ hρr (by linarith) hc

theorem cov904 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288246691/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882482531/2621440000 : ℝ) with hb | hb
  · exact ival (288246691/262144000 : ℝ) (2882482531/2621440000 : ℝ) (3964437969/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov905 hρ hρr (by linarith) hc

theorem cov903 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882451289/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288246691/262144000 : ℝ) with hb | hb
  · exact ival (2882451289/2621440000 : ℝ) (288246691/262144000 : ℝ) (7928891559/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov904 hρ hρr (by linarith) hc

theorem cov902 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720608917/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882451289/2621440000 : ℝ) with hb | hb
  · exact ival (720608917/655360000 : ℝ) (2882451289/2621440000 : ℝ) (396445359/131072000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov903 hρ hρr (by linarith) hc

theorem cov901 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882420047/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720608917/655360000 : ℝ) with hb | hb
  · exact ival (2882420047/2621440000 : ℝ) (720608917/655360000 : ℝ) (7928922801/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov902 hρ hρr (by linarith) hc

theorem cov900 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441202213/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882420047/2621440000 : ℝ) with hb | hb
  · exact ival (1441202213/1310720000 : ℝ) (2882420047/2621440000 : ℝ) (3964469211/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov901 hρ hρr (by linarith) hc

theorem cov899 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576477761/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441202213/1310720000 : ℝ) with hb | hb
  · exact ival (576477761/524288000 : ℝ) (1441202213/1310720000 : ℝ) (7928954043/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov900 hρ hρr (by linarith) hc

theorem cov898 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45037081/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576477761/524288000 : ℝ) with hb | hb
  · exact ival (45037081/40960000 : ℝ) (576477761/524288000 : ℝ) (123890151/40960000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov899 hρ hρr (by linarith) hc

theorem cov897 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882357563/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45037081/40960000 : ℝ) with hb | hb
  · exact ival (2882357563/2621440000 : ℝ) (45037081/40960000 : ℝ) (1585797057/524288000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov898 hρ hρr (by linarith) hc

theorem cov896 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441170971/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882357563/2621440000 : ℝ) with hb | hb
  · exact ival (1441170971/1310720000 : ℝ) (2882357563/2621440000 : ℝ) (3964500453/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov897 hρ hρr (by linarith) hc

theorem cov895 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882326321/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441170971/1310720000 : ℝ) with hb | hb
  · exact ival (2882326321/2621440000 : ℝ) (1441170971/1310720000 : ℝ) (7929016527/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov896 hρ hρr (by linarith) hc

theorem cov894 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28823107/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882326321/2621440000 : ℝ) with hb | hb
  · exact ival (28823107/26214400 : ℝ) (2882326321/2621440000 : ℝ) (1982258037/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov895 hρ hρr (by linarith) hc

theorem cov893 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882295079/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28823107/26214400 : ℝ) with hb | hb
  · exact ival (2882295079/2621440000 : ℝ) (28823107/26214400 : ℝ) (7929047769/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov894 hρ hρr (by linarith) hc

theorem cov892 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441139729/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882295079/2621440000 : ℝ) with hb | hb
  · exact ival (1441139729/1310720000 : ℝ) (2882295079/2621440000 : ℝ) (792906339/262144000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov893 hρ hρr (by linarith) hc

theorem cov891 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882263837/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441139729/1310720000 : ℝ) with hb | hb
  · exact ival (2882263837/2621440000 : ℝ) (1441139729/1310720000 : ℝ) (7929079011/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov892 hρ hρr (by linarith) hc

theorem cov890 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360281027/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882263837/2621440000 : ℝ) with hb | hb
  · exact ival (360281027/327680000 : ℝ) (2882263837/2621440000 : ℝ) (991136829/327680000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov891 hρ hρr (by linarith) hc

theorem cov889 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576446519/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360281027/327680000 : ℝ) with hb | hb
  · exact ival (576446519/524288000 : ℝ) (360281027/327680000 : ℝ) (7929110253/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov890 hρ hρr (by linarith) hc

theorem cov888 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441108487/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576446519/524288000 : ℝ) with hb | hb
  · exact ival (1441108487/1310720000 : ℝ) (576446519/524288000 : ℝ) (3964562937/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov889 hρ hρr (by linarith) hc

theorem cov887 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882201353/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441108487/1310720000 : ℝ) with hb | hb
  · exact ival (2882201353/2621440000 : ℝ) (1441108487/1310720000 : ℝ) (1585828299/524288000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov888 hρ hρr (by linarith) hc

theorem cov886 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720546433/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882201353/2621440000 : ℝ) with hb | hb
  · exact ival (720546433/655360000 : ℝ) (2882201353/2621440000 : ℝ) (1982289279/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov887 hρ hρr (by linarith) hc

theorem cov885 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882170111/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720546433/655360000 : ℝ) with hb | hb
  · exact ival (2882170111/2621440000 : ℝ) (720546433/655360000 : ℝ) (7929172737/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov886 hρ hρr (by linarith) hc

theorem cov884 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288215449/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882170111/2621440000 : ℝ) with hb | hb
  · exact ival (288215449/262144000 : ℝ) (2882170111/2621440000 : ℝ) (3964594179/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov885 hρ hρr (by linarith) hc

theorem cov883 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882138869/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288215449/262144000 : ℝ) with hb | hb
  · exact ival (2882138869/2621440000 : ℝ) (288215449/262144000 : ℝ) (7929203979/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov884 hρ hρr (by linarith) hc

theorem cov882 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180132703/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882138869/2621440000 : ℝ) with hb | hb
  · exact ival (180132703/163840000 : ℝ) (2882138869/2621440000 : ℝ) (19823049/6553600 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov883 hρ hρr (by linarith) hc

theorem cov881 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882107627/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180132703/163840000 : ℝ) with hb | hb
  · exact ival (2882107627/2621440000 : ℝ) (180132703/163840000 : ℝ) (7929235221/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov882 hρ hρr (by linarith) hc

theorem cov880 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441046003/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882107627/2621440000 : ℝ) with hb | hb
  · exact ival (1441046003/1310720000 : ℝ) (2882107627/2621440000 : ℝ) (3964625421/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov881 hρ hρr (by linarith) hc

theorem cov879 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576415277/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441046003/1310720000 : ℝ) with hb | hb
  · exact ival (576415277/524288000 : ℝ) (1441046003/1310720000 : ℝ) (7929266463/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov880 hρ hρr (by linarith) hc

theorem cov878 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720515191/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576415277/524288000 : ℝ) with hb | hb
  · exact ival (720515191/655360000 : ℝ) (576415277/524288000 : ℝ) (1982320521/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov879 hρ hρr (by linarith) hc

theorem cov877 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882045143/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720515191/655360000 : ℝ) with hb | hb
  · exact ival (2882045143/2621440000 : ℝ) (720515191/655360000 : ℝ) (1585859541/524288000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov878 hρ hρr (by linarith) hc

theorem cov876 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1441014761/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882045143/2621440000 : ℝ) with hb | hb
  · exact ival (1441014761/1310720000 : ℝ) (2882045143/2621440000 : ℝ) (3964656663/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov877 hρ hρr (by linarith) hc

theorem cov875 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2882013901/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1441014761/1310720000 : ℝ) with hb | hb
  · exact ival (2882013901/2621440000 : ℝ) (1441014761/1310720000 : ℝ) (7929328947/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov876 hρ hρr (by linarith) hc

theorem cov874 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72049957/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2882013901/2621440000 : ℝ) with hb | hb
  · exact ival (72049957/65536000 : ℝ) (2882013901/2621440000 : ℝ) (991168071/327680000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov875 hρ hρr (by linarith) hc

theorem cov873 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881982659/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72049957/65536000 : ℝ) with hb | hb
  · exact ival (2881982659/2621440000 : ℝ) (72049957/65536000 : ℝ) (7929360189/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov874 hρ hρr (by linarith) hc

theorem cov872 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440983519/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881982659/2621440000 : ℝ) with hb | hb
  · exact ival (1440983519/1310720000 : ℝ) (2881982659/2621440000 : ℝ) (792937581/262144000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov873 hρ hρr (by linarith) hc

theorem cov871 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881951417/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440983519/1310720000 : ℝ) with hb | hb
  · exact ival (2881951417/2621440000 : ℝ) (1440983519/1310720000 : ℝ) (7929391431/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov872 hρ hρr (by linarith) hc

theorem cov870 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720483949/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881951417/2621440000 : ℝ) with hb | hb
  · exact ival (720483949/655360000 : ℝ) (2881951417/2621440000 : ℝ) (1982351763/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov871 hρ hρr (by linarith) hc

theorem cov869 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115276807/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720483949/655360000 : ℝ) with hb | hb
  · exact ival (115276807/104857600 : ℝ) (720483949/655360000 : ℝ) (7929422673/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov870 hρ hρr (by linarith) hc

theorem cov868 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440952277/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115276807/104857600 : ℝ) with hb | hb
  · exact ival (1440952277/1310720000 : ℝ) (115276807/104857600 : ℝ) (3964719147/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov869 hρ hρr (by linarith) hc

theorem cov867 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881888933/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440952277/1310720000 : ℝ) with hb | hb
  · exact ival (2881888933/2621440000 : ℝ) (1440952277/1310720000 : ℝ) (1585890783/524288000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov868 hρ hρr (by linarith) hc

theorem cov866 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90058541/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881888933/2621440000 : ℝ) with hb | hb
  · exact ival (90058541/81920000 : ℝ) (2881888933/2621440000 : ℝ) (247795923/81920000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov867 hρ hρr (by linarith) hc

theorem cov865 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881857691/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90058541/81920000 : ℝ) with hb | hb
  · exact ival (2881857691/2621440000 : ℝ) (90058541/81920000 : ℝ) (7929485157/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov866 hρ hρr (by linarith) hc

theorem cov864 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288184207/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881857691/2621440000 : ℝ) with hb | hb
  · exact ival (288184207/262144000 : ℝ) (2881857691/2621440000 : ℝ) (3964750389/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov865 hρ hρr (by linarith) hc

theorem cov863 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881826449/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288184207/262144000 : ℝ) with hb | hb
  · exact ival (2881826449/2621440000 : ℝ) (288184207/262144000 : ℝ) (7929516399/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov864 hρ hρr (by linarith) hc

theorem cov862 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720452707/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881826449/2621440000 : ℝ) with hb | hb
  · exact ival (720452707/655360000 : ℝ) (2881826449/2621440000 : ℝ) (396476601/131072000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov863 hρ hρr (by linarith) hc

theorem cov861 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881795207/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720452707/655360000 : ℝ) with hb | hb
  · exact ival (2881795207/2621440000 : ℝ) (720452707/655360000 : ℝ) (7929547641/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov862 hρ hρr (by linarith) hc

theorem cov860 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440889793/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881795207/2621440000 : ℝ) with hb | hb
  · exact ival (1440889793/1310720000 : ℝ) (2881795207/2621440000 : ℝ) (3964781631/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov861 hρ hρr (by linarith) hc

theorem cov859 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576352793/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440889793/1310720000 : ℝ) with hb | hb
  · exact ival (576352793/524288000 : ℝ) (1440889793/1310720000 : ℝ) (7929578883/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov860 hρ hρr (by linarith) hc

theorem cov858 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360218543/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576352793/524288000 : ℝ) with hb | hb
  · exact ival (360218543/327680000 : ℝ) (576352793/524288000 : ℝ) (991199313/327680000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov859 hρ hρr (by linarith) hc

theorem cov857 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881732723/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360218543/327680000 : ℝ) with hb | hb
  · exact ival (2881732723/2621440000 : ℝ) (360218543/327680000 : ℝ) (63436881/20971520 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov858 hρ hρr (by linarith) hc

theorem cov856 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440858551/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881732723/2621440000 : ℝ) with hb | hb
  · exact ival (1440858551/1310720000 : ℝ) (2881732723/2621440000 : ℝ) (3964812873/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov857 hρ hρr (by linarith) hc

theorem cov855 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881701481/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440858551/1310720000 : ℝ) with hb | hb
  · exact ival (2881701481/2621440000 : ℝ) (1440858551/1310720000 : ℝ) (7929641367/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov856 hρ hρr (by linarith) hc

theorem cov854 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144084293/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881701481/2621440000 : ℝ) with hb | hb
  · exact ival (144084293/131072000 : ℝ) (2881701481/2621440000 : ℝ) (1982414247/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov855 hρ hρr (by linarith) hc

theorem cov853 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881670239/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144084293/131072000 : ℝ) with hb | hb
  · exact ival (2881670239/2621440000 : ℝ) (144084293/131072000 : ℝ) (7929672609/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov854 hρ hρr (by linarith) hc

theorem cov852 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440827309/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881670239/2621440000 : ℝ) with hb | hb
  · exact ival (1440827309/1310720000 : ℝ) (2881670239/2621440000 : ℝ) (792968823/262144000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov853 hρ hρr (by linarith) hc

theorem cov851 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881638997/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440827309/1310720000 : ℝ) with hb | hb
  · exact ival (2881638997/2621440000 : ℝ) (1440827309/1310720000 : ℝ) (7929703851/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov852 hρ hρr (by linarith) hc

theorem cov850 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180101461/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881638997/2621440000 : ℝ) with hb | hb
  · exact ival (180101461/163840000 : ℝ) (2881638997/2621440000 : ℝ) (495607467/163840000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov851 hρ hρr (by linarith) hc

theorem cov849 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576321551/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180101461/163840000 : ℝ) with hb | hb
  · exact ival (576321551/524288000 : ℝ) (180101461/163840000 : ℝ) (7929735093/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov850 hρ hρr (by linarith) hc

theorem cov848 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440796067/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576321551/524288000 : ℝ) with hb | hb
  · exact ival (1440796067/1310720000 : ℝ) (576321551/524288000 : ℝ) (3964875357/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov849 hρ hρr (by linarith) hc

theorem cov847 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881576513/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440796067/1310720000 : ℝ) with hb | hb
  · exact ival (2881576513/2621440000 : ℝ) (1440796067/1310720000 : ℝ) (1585953267/524288000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov848 hρ hρr (by linarith) hc

theorem cov846 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720390223/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881576513/2621440000 : ℝ) with hb | hb
  · exact ival (720390223/655360000 : ℝ) (2881576513/2621440000 : ℝ) (1982445489/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov847 hρ hρr (by linarith) hc

theorem cov845 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881545271/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720390223/655360000 : ℝ) with hb | hb
  · exact ival (2881545271/2621440000 : ℝ) (720390223/655360000 : ℝ) (7929797577/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov846 hρ hρr (by linarith) hc

theorem cov844 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57630593/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881545271/2621440000 : ℝ) with hb | hb
  · exact ival (57630593/52428800 : ℝ) (2881545271/2621440000 : ℝ) (3964906599/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov845 hρ hρr (by linarith) hc

theorem cov843 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881514029/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57630593/52428800 : ℝ) with hb | hb
  · exact ival (2881514029/2621440000 : ℝ) (57630593/52428800 : ℝ) (7929828819/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov844 hρ hρr (by linarith) hc

theorem cov842 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360187301/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881514029/2621440000 : ℝ) with hb | hb
  · exact ival (360187301/327680000 : ℝ) (2881514029/2621440000 : ℝ) (198246111/65536000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov843 hρ hρr (by linarith) hc

theorem cov841 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881482787/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360187301/327680000 : ℝ) with hb | hb
  · exact ival (2881482787/2621440000 : ℝ) (360187301/327680000 : ℝ) (7929860061/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov842 hρ hρr (by linarith) hc

theorem cov840 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440733583/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881482787/2621440000 : ℝ) with hb | hb
  · exact ival (1440733583/1310720000 : ℝ) (2881482787/2621440000 : ℝ) (3964937841/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov841 hρ hρr (by linarith) hc

theorem cov839 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576290309/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440733583/1310720000 : ℝ) with hb | hb
  · exact ival (576290309/524288000 : ℝ) (1440733583/1310720000 : ℝ) (7929891303/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov840 hρ hρr (by linarith) hc

theorem cov838 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720358981/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576290309/524288000 : ℝ) with hb | hb
  · exact ival (720358981/655360000 : ℝ) (576290309/524288000 : ℝ) (1982476731/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov839 hρ hρr (by linarith) hc

theorem cov837 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881420303/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720358981/655360000 : ℝ) with hb | hb
  · exact ival (2881420303/2621440000 : ℝ) (720358981/655360000 : ℝ) (1585984509/524288000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov838 hρ hρr (by linarith) hc

theorem cov836 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440702341/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881420303/2621440000 : ℝ) with hb | hb
  · exact ival (1440702341/1310720000 : ℝ) (2881420303/2621440000 : ℝ) (3964969083/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov837 hρ hρr (by linarith) hc

theorem cov835 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881389061/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440702341/1310720000 : ℝ) with hb | hb
  · exact ival (2881389061/2621440000 : ℝ) (1440702341/1310720000 : ℝ) (7929953787/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov836 hρ hρr (by linarith) hc

theorem cov834 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2251073/2048000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881389061/2621440000 : ℝ) with hb | hb
  · exact ival (2251073/2048000 : ℝ) (2881389061/2621440000 : ℝ) (30976443/10240000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov835 hρ hρr (by linarith) hc

theorem cov833 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881357819/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2251073/2048000 : ℝ) with hb | hb
  · exact ival (2881357819/2621440000 : ℝ) (2251073/2048000 : ℝ) (7929985029/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov834 hρ hρr (by linarith) hc

theorem cov832 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440671099/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881357819/2621440000 : ℝ) with hb | hb
  · exact ival (1440671099/1310720000 : ℝ) (2881357819/2621440000 : ℝ) (158600013/52428800 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov833 hρ hρr (by linarith) hc

theorem cov831 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881326577/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440671099/1310720000 : ℝ) with hb | hb
  · exact ival (2881326577/2621440000 : ℝ) (1440671099/1310720000 : ℝ) (7930016271/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov832 hρ hρr (by linarith) hc

theorem cov830 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720327739/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881326577/2621440000 : ℝ) with hb | hb
  · exact ival (720327739/655360000 : ℝ) (2881326577/2621440000 : ℝ) (1982507973/655360000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov831 hρ hρr (by linarith) hc

theorem cov829 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576259067/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720327739/655360000 : ℝ) with hb | hb
  · exact ival (576259067/524288000 : ℝ) (720327739/655360000 : ℝ) (7930047513/2621440000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov830 hρ hρr (by linarith) hc

theorem cov828 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440639857/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576259067/524288000 : ℝ) with hb | hb
  · exact ival (1440639857/1310720000 : ℝ) (576259067/524288000 : ℝ) (3965031567/1310720000 : ℝ) (563/512 : ℝ) (1549/512 : ℝ) (59346877/625000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov829 hρ hρr (by linarith) hc

theorem cov827 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881264093/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440639857/1310720000 : ℝ) with hb | hb
  · exact ival (2881264093/2621440000 : ℝ) (1440639857/1310720000 : ℝ) (1586015751/524288000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov828 hρ hρr (by linarith) hc

theorem cov826 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360156059/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881264093/2621440000 : ℝ) with hb | hb
  · exact ival (360156059/327680000 : ℝ) (2881264093/2621440000 : ℝ) (991261797/327680000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov827 hρ hρr (by linarith) hc

theorem cov825 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881232851/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360156059/327680000 : ℝ) with hb | hb
  · exact ival (2881232851/2621440000 : ℝ) (360156059/327680000 : ℝ) (7930109997/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov826 hρ hρr (by linarith) hc

theorem cov824 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288121723/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881232851/2621440000 : ℝ) with hb | hb
  · exact ival (288121723/262144000 : ℝ) (2881232851/2621440000 : ℝ) (3965062809/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov825 hρ hρr (by linarith) hc

theorem cov823 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881201609/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288121723/262144000 : ℝ) with hb | hb
  · exact ival (2881201609/2621440000 : ℝ) (288121723/262144000 : ℝ) (7930141239/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov824 hρ hρr (by linarith) hc

theorem cov822 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720296497/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881201609/2621440000 : ℝ) with hb | hb
  · exact ival (720296497/655360000 : ℝ) (2881201609/2621440000 : ℝ) (396507843/131072000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov823 hρ hρr (by linarith) hc

theorem cov821 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881170367/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720296497/655360000 : ℝ) with hb | hb
  · exact ival (2881170367/2621440000 : ℝ) (720296497/655360000 : ℝ) (7930172481/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov822 hρ hρr (by linarith) hc

theorem cov820 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440577373/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881170367/2621440000 : ℝ) with hb | hb
  · exact ival (1440577373/1310720000 : ℝ) (2881170367/2621440000 : ℝ) (3965094051/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov821 hρ hρr (by linarith) hc

theorem cov819 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23049113/20971520 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440577373/1310720000 : ℝ) with hb | hb
  · exact ival (23049113/20971520 : ℝ) (1440577373/1310720000 : ℝ) (7930203723/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov820 hρ hρr (by linarith) hc

theorem cov818 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180070219/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23049113/20971520 : ℝ) with hb | hb
  · exact ival (180070219/163840000 : ℝ) (23049113/20971520 : ℝ) (495638709/163840000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov819 hρ hρr (by linarith) hc

theorem cov817 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881107883/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180070219/163840000 : ℝ) with hb | hb
  · exact ival (2881107883/2621440000 : ℝ) (180070219/163840000 : ℝ) (1586046993/524288000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov818 hρ hρr (by linarith) hc

theorem cov816 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440546131/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881107883/2621440000 : ℝ) with hb | hb
  · exact ival (1440546131/1310720000 : ℝ) (2881107883/2621440000 : ℝ) (3965125293/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov817 hρ hρr (by linarith) hc

theorem cov815 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881076641/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440546131/1310720000 : ℝ) with hb | hb
  · exact ival (2881076641/2621440000 : ℝ) (1440546131/1310720000 : ℝ) (7930266207/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov816 hρ hρr (by linarith) hc

theorem cov814 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144053051/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881076641/2621440000 : ℝ) with hb | hb
  · exact ival (144053051/131072000 : ℝ) (2881076641/2621440000 : ℝ) (1982570457/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov815 hρ hρr (by linarith) hc

theorem cov813 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881045399/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144053051/131072000 : ℝ) with hb | hb
  · exact ival (2881045399/2621440000 : ℝ) (144053051/131072000 : ℝ) (7930297449/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov814 hρ hρr (by linarith) hc

theorem cov812 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440514889/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881045399/2621440000 : ℝ) with hb | hb
  · exact ival (1440514889/1310720000 : ℝ) (2881045399/2621440000 : ℝ) (793031307/262144000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov813 hρ hρr (by linarith) hc

theorem cov811 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2881014157/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440514889/1310720000 : ℝ) with hb | hb
  · exact ival (2881014157/2621440000 : ℝ) (1440514889/1310720000 : ℝ) (7930328691/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov812 hρ hρr (by linarith) hc

theorem cov810 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360124817/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2881014157/2621440000 : ℝ) with hb | hb
  · exact ival (360124817/327680000 : ℝ) (2881014157/2621440000 : ℝ) (991293039/327680000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov811 hρ hρr (by linarith) hc

theorem cov809 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576196583/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360124817/327680000 : ℝ) with hb | hb
  · exact ival (576196583/524288000 : ℝ) (360124817/327680000 : ℝ) (7930359933/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov810 hρ hρr (by linarith) hc

theorem cov808 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440483647/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576196583/524288000 : ℝ) with hb | hb
  · exact ival (1440483647/1310720000 : ℝ) (576196583/524288000 : ℝ) (3965187777/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov809 hρ hρr (by linarith) hc

theorem cov807 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880951673/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440483647/1310720000 : ℝ) with hb | hb
  · exact ival (2880951673/2621440000 : ℝ) (1440483647/1310720000 : ℝ) (317215647/104857600 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov808 hρ hρr (by linarith) hc

theorem cov806 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720234013/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880951673/2621440000 : ℝ) with hb | hb
  · exact ival (720234013/655360000 : ℝ) (2880951673/2621440000 : ℝ) (1982601699/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov807 hρ hρr (by linarith) hc

theorem cov805 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880920431/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720234013/655360000 : ℝ) with hb | hb
  · exact ival (2880920431/2621440000 : ℝ) (720234013/655360000 : ℝ) (7930422417/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov806 hρ hρr (by linarith) hc

theorem cov804 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288090481/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880920431/2621440000 : ℝ) with hb | hb
  · exact ival (288090481/262144000 : ℝ) (2880920431/2621440000 : ℝ) (3965219019/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov805 hρ hρr (by linarith) hc

theorem cov803 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880889189/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288090481/262144000 : ℝ) with hb | hb
  · exact ival (2880889189/2621440000 : ℝ) (288090481/262144000 : ℝ) (7930453659/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov804 hρ hρr (by linarith) hc

theorem cov802 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90027299/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880889189/2621440000 : ℝ) with hb | hb
  · exact ival (90027299/81920000 : ℝ) (2880889189/2621440000 : ℝ) (49565433/16384000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov803 hρ hρr (by linarith) hc

theorem cov801 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880857947/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90027299/81920000 : ℝ) with hb | hb
  · exact ival (2880857947/2621440000 : ℝ) (90027299/81920000 : ℝ) (7930484901/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov802 hρ hρr (by linarith) hc

theorem cov800 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440421163/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880857947/2621440000 : ℝ) with hb | hb
  · exact ival (1440421163/1310720000 : ℝ) (2880857947/2621440000 : ℝ) (3965250261/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov801 hρ hρr (by linarith) hc

theorem cov799 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576165341/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440421163/1310720000 : ℝ) with hb | hb
  · exact ival (576165341/524288000 : ℝ) (1440421163/1310720000 : ℝ) (7930516143/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov800 hρ hρr (by linarith) hc

theorem cov798 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720202771/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576165341/524288000 : ℝ) with hb | hb
  · exact ival (720202771/655360000 : ℝ) (576165341/524288000 : ℝ) (1982632941/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov799 hρ hρr (by linarith) hc

theorem cov797 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880795463/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720202771/655360000 : ℝ) with hb | hb
  · exact ival (2880795463/2621440000 : ℝ) (720202771/655360000 : ℝ) (1586109477/524288000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov798 hρ hρr (by linarith) hc

theorem cov796 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440389921/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880795463/2621440000 : ℝ) with hb | hb
  · exact ival (1440389921/1310720000 : ℝ) (2880795463/2621440000 : ℝ) (3965281503/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov797 hρ hρr (by linarith) hc

theorem cov795 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880764221/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440389921/1310720000 : ℝ) with hb | hb
  · exact ival (2880764221/2621440000 : ℝ) (1440389921/1310720000 : ℝ) (7930578627/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov796 hρ hρr (by linarith) hc

theorem cov794 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14403743/13107200 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880764221/2621440000 : ℝ) with hb | hb
  · exact ival (14403743/13107200 : ℝ) (2880764221/2621440000 : ℝ) (991324281/327680000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov795 hρ hρr (by linarith) hc

theorem cov793 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880732979/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14403743/13107200 : ℝ) with hb | hb
  · exact ival (2880732979/2621440000 : ℝ) (14403743/13107200 : ℝ) (7930609869/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov794 hρ hρr (by linarith) hc

theorem cov792 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440358679/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880732979/2621440000 : ℝ) with hb | hb
  · exact ival (1440358679/1310720000 : ℝ) (2880732979/2621440000 : ℝ) (793062549/262144000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov793 hρ hρr (by linarith) hc

theorem cov791 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880701737/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440358679/1310720000 : ℝ) with hb | hb
  · exact ival (2880701737/2621440000 : ℝ) (1440358679/1310720000 : ℝ) (7930641111/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov792 hρ hρr (by linarith) hc

theorem cov790 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720171529/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880701737/2621440000 : ℝ) with hb | hb
  · exact ival (720171529/655360000 : ℝ) (2880701737/2621440000 : ℝ) (1982664183/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov791 hρ hρr (by linarith) hc

theorem cov789 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576134099/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720171529/655360000 : ℝ) with hb | hb
  · exact ival (576134099/524288000 : ℝ) (720171529/655360000 : ℝ) (7930672353/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov790 hρ hρr (by linarith) hc

theorem cov788 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440327437/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576134099/524288000 : ℝ) with hb | hb
  · exact ival (1440327437/1310720000 : ℝ) (576134099/524288000 : ℝ) (3965343987/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov789 hρ hρr (by linarith) hc

theorem cov787 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880639253/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440327437/1310720000 : ℝ) with hb | hb
  · exact ival (2880639253/2621440000 : ℝ) (1440327437/1310720000 : ℝ) (1586140719/524288000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov788 hρ hρr (by linarith) hc

theorem cov786 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (180038977/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880639253/2621440000 : ℝ) with hb | hb
  · exact ival (180038977/163840000 : ℝ) (2880639253/2621440000 : ℝ) (495669951/163840000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov787 hρ hρr (by linarith) hc

theorem cov785 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880608011/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (180038977/163840000 : ℝ) with hb | hb
  · exact ival (2880608011/2621440000 : ℝ) (180038977/163840000 : ℝ) (7930734837/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov786 hρ hρr (by linarith) hc

theorem cov784 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288059239/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880608011/2621440000 : ℝ) with hb | hb
  · exact ival (288059239/262144000 : ℝ) (2880608011/2621440000 : ℝ) (3965375229/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov785 hρ hρr (by linarith) hc

theorem cov783 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880576769/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288059239/262144000 : ℝ) with hb | hb
  · exact ival (2880576769/2621440000 : ℝ) (288059239/262144000 : ℝ) (7930766079/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov784 hρ hρr (by linarith) hc

theorem cov782 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720140287/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880576769/2621440000 : ℝ) with hb | hb
  · exact ival (720140287/655360000 : ℝ) (2880576769/2621440000 : ℝ) (79307817/26214400 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov783 hρ hρr (by linarith) hc

theorem cov781 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880545527/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720140287/655360000 : ℝ) with hb | hb
  · exact ival (2880545527/2621440000 : ℝ) (720140287/655360000 : ℝ) (7930797321/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov782 hρ hρr (by linarith) hc

theorem cov780 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440264953/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880545527/2621440000 : ℝ) with hb | hb
  · exact ival (1440264953/1310720000 : ℝ) (2880545527/2621440000 : ℝ) (3965406471/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov781 hρ hρr (by linarith) hc

theorem cov779 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576102857/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440264953/1310720000 : ℝ) with hb | hb
  · exact ival (576102857/524288000 : ℝ) (1440264953/1310720000 : ℝ) (7930828563/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov780 hρ hρr (by linarith) hc

theorem cov778 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360062333/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576102857/524288000 : ℝ) with hb | hb
  · exact ival (360062333/327680000 : ℝ) (576102857/524288000 : ℝ) (991355523/327680000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov779 hρ hρr (by linarith) hc

theorem cov777 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880483043/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360062333/327680000 : ℝ) with hb | hb
  · exact ival (2880483043/2621440000 : ℝ) (360062333/327680000 : ℝ) (1586171961/524288000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov778 hρ hρr (by linarith) hc

theorem cov776 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440233711/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880483043/2621440000 : ℝ) with hb | hb
  · exact ival (1440233711/1310720000 : ℝ) (2880483043/2621440000 : ℝ) (3965437713/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov777 hρ hρr (by linarith) hc

theorem cov775 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880451801/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440233711/1310720000 : ℝ) with hb | hb
  · exact ival (2880451801/2621440000 : ℝ) (1440233711/1310720000 : ℝ) (7930891047/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov776 hρ hρr (by linarith) hc

theorem cov774 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144021809/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880451801/2621440000 : ℝ) with hb | hb
  · exact ival (144021809/131072000 : ℝ) (2880451801/2621440000 : ℝ) (1982726667/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov775 hρ hρr (by linarith) hc

theorem cov773 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880420559/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144021809/131072000 : ℝ) with hb | hb
  · exact ival (2880420559/2621440000 : ℝ) (144021809/131072000 : ℝ) (7930922289/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov774 hρ hρr (by linarith) hc

theorem cov772 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440202469/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880420559/2621440000 : ℝ) with hb | hb
  · exact ival (1440202469/1310720000 : ℝ) (2880420559/2621440000 : ℝ) (793093791/262144000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov773 hρ hρr (by linarith) hc

theorem cov771 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880389317/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440202469/1310720000 : ℝ) with hb | hb
  · exact ival (2880389317/2621440000 : ℝ) (1440202469/1310720000 : ℝ) (7930953531/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov772 hρ hρr (by linarith) hc

theorem cov770 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45005839/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880389317/2621440000 : ℝ) with hb | hb
  · exact ival (45005839/40960000 : ℝ) (2880389317/2621440000 : ℝ) (123921393/40960000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov771 hρ hρr (by linarith) hc

theorem cov769 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115214323/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45005839/40960000 : ℝ) with hb | hb
  · exact ival (115214323/104857600 : ℝ) (45005839/40960000 : ℝ) (7930984773/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov770 hρ hρr (by linarith) hc

theorem cov768 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440171227/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115214323/104857600 : ℝ) with hb | hb
  · exact ival (1440171227/1310720000 : ℝ) (115214323/104857600 : ℝ) (3965500197/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov769 hρ hρr (by linarith) hc

theorem cov767 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880326833/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440171227/1310720000 : ℝ) with hb | hb
  · exact ival (2880326833/2621440000 : ℝ) (1440171227/1310720000 : ℝ) (1586203203/524288000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov768 hρ hρr (by linarith) hc

theorem cov766 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720077803/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880326833/2621440000 : ℝ) with hb | hb
  · exact ival (720077803/655360000 : ℝ) (2880326833/2621440000 : ℝ) (1982757909/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov767 hρ hρr (by linarith) hc

theorem cov765 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880295591/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720077803/655360000 : ℝ) with hb | hb
  · exact ival (2880295591/2621440000 : ℝ) (720077803/655360000 : ℝ) (7931047257/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov766 hρ hρr (by linarith) hc

theorem cov764 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (288027997/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880295591/2621440000 : ℝ) with hb | hb
  · exact ival (288027997/262144000 : ℝ) (2880295591/2621440000 : ℝ) (3965531439/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov765 hρ hρr (by linarith) hc

theorem cov763 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880264349/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (288027997/262144000 : ℝ) with hb | hb
  · exact ival (2880264349/2621440000 : ℝ) (288027997/262144000 : ℝ) (7931078499/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov764 hρ hρr (by linarith) hc

theorem cov762 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (360031091/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880264349/2621440000 : ℝ) with hb | hb
  · exact ival (360031091/327680000 : ℝ) (2880264349/2621440000 : ℝ) (198277353/65536000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov763 hρ hρr (by linarith) hc

theorem cov761 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880233107/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (360031091/327680000 : ℝ) with hb | hb
  · exact ival (2880233107/2621440000 : ℝ) (360031091/327680000 : ℝ) (7931109741/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov762 hρ hρr (by linarith) hc

theorem cov760 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440108743/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880233107/2621440000 : ℝ) with hb | hb
  · exact ival (1440108743/1310720000 : ℝ) (2880233107/2621440000 : ℝ) (3965562681/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov761 hρ hρr (by linarith) hc

theorem cov759 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576040373/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440108743/1310720000 : ℝ) with hb | hb
  · exact ival (576040373/524288000 : ℝ) (1440108743/1310720000 : ℝ) (7931140983/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov760 hρ hρr (by linarith) hc

theorem cov758 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720046561/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576040373/524288000 : ℝ) with hb | hb
  · exact ival (720046561/655360000 : ℝ) (576040373/524288000 : ℝ) (1982789151/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov759 hρ hρr (by linarith) hc

theorem cov757 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880170623/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720046561/655360000 : ℝ) with hb | hb
  · exact ival (2880170623/2621440000 : ℝ) (720046561/655360000 : ℝ) (317246889/104857600 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov758 hρ hρr (by linarith) hc

theorem cov756 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440077501/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880170623/2621440000 : ℝ) with hb | hb
  · exact ival (1440077501/1310720000 : ℝ) (2880170623/2621440000 : ℝ) (3965593923/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov757 hρ hρr (by linarith) hc

theorem cov755 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880139381/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440077501/1310720000 : ℝ) with hb | hb
  · exact ival (2880139381/2621440000 : ℝ) (1440077501/1310720000 : ℝ) (7931203467/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov756 hρ hρr (by linarith) hc

theorem cov754 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36001547/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880139381/2621440000 : ℝ) with hb | hb
  · exact ival (36001547/32768000 : ℝ) (2880139381/2621440000 : ℝ) (495701193/163840000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov755 hρ hρr (by linarith) hc

theorem cov753 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880108139/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36001547/32768000 : ℝ) with hb | hb
  · exact ival (2880108139/2621440000 : ℝ) (36001547/32768000 : ℝ) (7931234709/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov754 hρ hρr (by linarith) hc

theorem cov752 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440046259/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880108139/2621440000 : ℝ) with hb | hb
  · exact ival (1440046259/1310720000 : ℝ) (2880108139/2621440000 : ℝ) (793125033/262144000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov753 hρ hρr (by linarith) hc

theorem cov751 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880076897/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440046259/1310720000 : ℝ) with hb | hb
  · exact ival (2880076897/2621440000 : ℝ) (1440046259/1310720000 : ℝ) (7931265951/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov752 hρ hρr (by linarith) hc

theorem cov750 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (720015319/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880076897/2621440000 : ℝ) with hb | hb
  · exact ival (720015319/655360000 : ℝ) (2880076897/2621440000 : ℝ) (1982820393/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov751 hρ hρr (by linarith) hc

theorem cov749 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (576009131/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (720015319/655360000 : ℝ) with hb | hb
  · exact ival (576009131/524288000 : ℝ) (720015319/655360000 : ℝ) (7931297193/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov750 hρ hρr (by linarith) hc

theorem cov748 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1440015017/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (576009131/524288000 : ℝ) with hb | hb
  · exact ival (1440015017/1310720000 : ℝ) (576009131/524288000 : ℝ) (3965656407/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov749 hρ hρr (by linarith) hc

theorem cov747 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2880014413/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1440015017/1310720000 : ℝ) with hb | hb
  · exact ival (2880014413/2621440000 : ℝ) (1440015017/1310720000 : ℝ) (1586265687/524288000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov748 hρ hρr (by linarith) hc

theorem cov746 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359999849/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2880014413/2621440000 : ℝ) with hb | hb
  · exact ival (359999849/327680000 : ℝ) (2880014413/2621440000 : ℝ) (991418007/327680000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov747 hρ hρr (by linarith) hc

theorem cov745 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2879983171/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359999849/327680000 : ℝ) with hb | hb
  · exact ival (2879983171/2621440000 : ℝ) (359999849/327680000 : ℝ) (7931359677/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov746 hρ hρr (by linarith) hc

theorem cov744 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57599351/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2879983171/2621440000 : ℝ) with hb | hb
  · exact ival (57599351/52428800 : ℝ) (2879983171/2621440000 : ℝ) (3965687649/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov745 hρ hρr (by linarith) hc

theorem cov743 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2879951929/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57599351/52428800 : ℝ) with hb | hb
  · exact ival (2879951929/2621440000 : ℝ) (57599351/52428800 : ℝ) (7931390919/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov744 hρ hρr (by linarith) hc

theorem cov742 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719984077/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2879951929/2621440000 : ℝ) with hb | hb
  · exact ival (719984077/655360000 : ℝ) (2879951929/2621440000 : ℝ) (396570327/131072000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov743 hρ hρr (by linarith) hc

theorem cov741 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2879920687/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719984077/655360000 : ℝ) with hb | hb
  · exact ival (2879920687/2621440000 : ℝ) (719984077/655360000 : ℝ) (7931422161/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov742 hρ hρr (by linarith) hc

theorem cov740 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439952533/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2879920687/2621440000 : ℝ) with hb | hb
  · exact ival (1439952533/1310720000 : ℝ) (2879920687/2621440000 : ℝ) (3965718891/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov741 hρ hρr (by linarith) hc

theorem cov739 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (575977889/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439952533/1310720000 : ℝ) with hb | hb
  · exact ival (575977889/524288000 : ℝ) (1439952533/1310720000 : ℝ) (7931453403/2621440000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov740 hρ hρr (by linarith) hc

theorem cov738 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89996057/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (575977889/524288000 : ℝ) with hb | hb
  · exact ival (89996057/81920000 : ℝ) (575977889/524288000 : ℝ) (247858407/81920000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov739 hρ hρr (by linarith) hc

theorem cov737 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439921291/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89996057/81920000 : ℝ) with hb | hb
  · exact ival (1439921291/1310720000 : ℝ) (89996057/81920000 : ℝ) (3965750133/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov738 hρ hρr (by linarith) hc

theorem cov736 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143990567/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439921291/1310720000 : ℝ) with hb | hb
  · exact ival (143990567/131072000 : ℝ) (1439921291/1310720000 : ℝ) (1982882877/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov737 hρ hρr (by linarith) hc

theorem cov735 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439890049/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143990567/131072000 : ℝ) with hb | hb
  · exact ival (1439890049/1310720000 : ℝ) (143990567/131072000 : ℝ) (31726251/10485760 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov736 hρ hρr (by linarith) hc

theorem cov734 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359968607/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439890049/1310720000 : ℝ) with hb | hb
  · exact ival (359968607/327680000 : ℝ) (1439890049/1310720000 : ℝ) (991449249/327680000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov735 hρ hρr (by linarith) hc

theorem cov733 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439858807/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359968607/327680000 : ℝ) with hb | hb
  · exact ival (1439858807/1310720000 : ℝ) (359968607/327680000 : ℝ) (3965812617/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov734 hρ hρr (by linarith) hc

theorem cov732 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719921593/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439858807/1310720000 : ℝ) with hb | hb
  · exact ival (719921593/655360000 : ℝ) (1439858807/1310720000 : ℝ) (1982914119/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov733 hρ hρr (by linarith) hc

theorem cov731 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287965513/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719921593/655360000 : ℝ) with hb | hb
  · exact ival (287965513/262144000 : ℝ) (719921593/655360000 : ℝ) (3965843859/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov732 hρ hρr (by linarith) hc

theorem cov730 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179976493/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287965513/262144000 : ℝ) with hb | hb
  · exact ival (179976493/163840000 : ℝ) (287965513/262144000 : ℝ) (99146487/32768000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov731 hρ hρr (by linarith) hc

theorem cov729 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439796323/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179976493/163840000 : ℝ) with hb | hb
  · exact ival (1439796323/1310720000 : ℝ) (179976493/163840000 : ℝ) (3965875101/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov730 hρ hρr (by linarith) hc

theorem cov728 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719890351/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439796323/1310720000 : ℝ) with hb | hb
  · exact ival (719890351/655360000 : ℝ) (1439796323/1310720000 : ℝ) (1982945361/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov729 hρ hρr (by linarith) hc

theorem cov727 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439765081/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719890351/655360000 : ℝ) with hb | hb
  · exact ival (1439765081/1310720000 : ℝ) (719890351/655360000 : ℝ) (3965906343/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov728 hρ hρr (by linarith) hc

theorem cov726 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71987473/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439765081/1310720000 : ℝ) with hb | hb
  · exact ival (71987473/65536000 : ℝ) (1439765081/1310720000 : ℝ) (991480491/327680000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov727 hρ hρr (by linarith) hc

theorem cov725 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439733839/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71987473/65536000 : ℝ) with hb | hb
  · exact ival (1439733839/1310720000 : ℝ) (71987473/65536000 : ℝ) (793187517/262144000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov726 hρ hρr (by linarith) hc

theorem cov724 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719859109/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439733839/1310720000 : ℝ) with hb | hb
  · exact ival (719859109/655360000 : ℝ) (1439733839/1310720000 : ℝ) (1982976603/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov725 hρ hρr (by linarith) hc

theorem cov723 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439702597/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719859109/655360000 : ℝ) with hb | hb
  · exact ival (1439702597/1310720000 : ℝ) (719859109/655360000 : ℝ) (3965968827/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov724 hρ hρr (by linarith) hc

theorem cov722 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22495109/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439702597/1310720000 : ℝ) with hb | hb
  · exact ival (22495109/20480000 : ℝ) (1439702597/1310720000 : ℝ) (61968507/20480000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov723 hρ hρr (by linarith) hc

theorem cov721 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287934271/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22495109/20480000 : ℝ) with hb | hb
  · exact ival (287934271/262144000 : ℝ) (22495109/20480000 : ℝ) (3966000069/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov722 hρ hρr (by linarith) hc

theorem cov720 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719827867/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287934271/262144000 : ℝ) with hb | hb
  · exact ival (719827867/655360000 : ℝ) (287934271/262144000 : ℝ) (396601569/131072000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov721 hρ hρr (by linarith) hc

theorem cov719 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439640113/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719827867/655360000 : ℝ) with hb | hb
  · exact ival (1439640113/1310720000 : ℝ) (719827867/655360000 : ℝ) (3966031311/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov720 hρ hρr (by linarith) hc

theorem cov718 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359906123/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439640113/1310720000 : ℝ) with hb | hb
  · exact ival (359906123/327680000 : ℝ) (1439640113/1310720000 : ℝ) (991511733/327680000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov719 hρ hρr (by linarith) hc

theorem cov717 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439608871/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359906123/327680000 : ℝ) with hb | hb
  · exact ival (1439608871/1310720000 : ℝ) (359906123/327680000 : ℝ) (3966062553/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov718 hρ hρr (by linarith) hc

theorem cov716 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5758373/5242880 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439608871/1310720000 : ℝ) with hb | hb
  · exact ival (5758373/5242880 : ℝ) (1439608871/1310720000 : ℝ) (1983039087/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov717 hρ hρr (by linarith) hc

theorem cov715 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439577629/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5758373/5242880 : ℝ) with hb | hb
  · exact ival (1439577629/1310720000 : ℝ) (5758373/5242880 : ℝ) (793218759/262144000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov716 hρ hρr (by linarith) hc

theorem cov714 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179945251/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439577629/1310720000 : ℝ) with hb | hb
  · exact ival (179945251/163840000 : ℝ) (1439577629/1310720000 : ℝ) (495763677/163840000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov715 hρ hρr (by linarith) hc

theorem cov713 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439546387/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179945251/163840000 : ℝ) with hb | hb
  · exact ival (1439546387/1310720000 : ℝ) (179945251/163840000 : ℝ) (3966125037/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov714 hρ hρr (by linarith) hc

theorem cov712 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719765383/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439546387/1310720000 : ℝ) with hb | hb
  · exact ival (719765383/655360000 : ℝ) (1439546387/1310720000 : ℝ) (1983070329/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov713 hρ hρr (by linarith) hc

theorem cov711 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287903029/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719765383/655360000 : ℝ) with hb | hb
  · exact ival (287903029/262144000 : ℝ) (719765383/655360000 : ℝ) (3966156279/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov712 hρ hρr (by linarith) hc

theorem cov710 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359874881/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287903029/262144000 : ℝ) with hb | hb
  · exact ival (359874881/327680000 : ℝ) (287903029/262144000 : ℝ) (39661719/13107200 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov711 hρ hρr (by linarith) hc

theorem cov709 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439483903/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359874881/327680000 : ℝ) with hb | hb
  · exact ival (1439483903/1310720000 : ℝ) (359874881/327680000 : ℝ) (3966187521/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov710 hρ hρr (by linarith) hc

theorem cov708 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719734141/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439483903/1310720000 : ℝ) with hb | hb
  · exact ival (719734141/655360000 : ℝ) (1439483903/1310720000 : ℝ) (1983101571/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov709 hρ hρr (by linarith) hc

theorem cov707 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439452661/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719734141/655360000 : ℝ) with hb | hb
  · exact ival (1439452661/1310720000 : ℝ) (719734141/655360000 : ℝ) (3966218763/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov708 hρ hρr (by linarith) hc

theorem cov706 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17992963/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439452661/1310720000 : ℝ) with hb | hb
  · exact ival (17992963/16384000 : ℝ) (1439452661/1310720000 : ℝ) (247889649/81920000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov707 hρ hρr (by linarith) hc

theorem cov705 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439421419/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17992963/16384000 : ℝ) with hb | hb
  · exact ival (1439421419/1310720000 : ℝ) (17992963/16384000 : ℝ) (793250001/262144000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov706 hρ hρr (by linarith) hc

theorem cov704 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719702899/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439421419/1310720000 : ℝ) with hb | hb
  · exact ival (719702899/655360000 : ℝ) (1439421419/1310720000 : ℝ) (1983132813/655360000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov705 hρ hρr (by linarith) hc

theorem cov703 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439390177/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719702899/655360000 : ℝ) with hb | hb
  · exact ival (1439390177/1310720000 : ℝ) (719702899/655360000 : ℝ) (3966281247/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov704 hρ hρr (by linarith) hc

theorem cov702 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359843639/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439390177/1310720000 : ℝ) with hb | hb
  · exact ival (359843639/327680000 : ℝ) (1439390177/1310720000 : ℝ) (991574217/327680000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov703 hρ hρr (by linarith) hc

theorem cov701 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287871787/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359843639/327680000 : ℝ) with hb | hb
  · exact ival (287871787/262144000 : ℝ) (359843639/327680000 : ℝ) (3966312489/1310720000 : ℝ) (1125/1024 : ℝ) (1549/512 : ℝ) (940665091/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov702 hρ hρr (by linarith) hc

theorem cov700 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719671657/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287871787/262144000 : ℝ) with hb | hb
  · exact ival (719671657/655360000 : ℝ) (287871787/262144000 : ℝ) (396632811/131072000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov701 hρ hρr (by linarith) hc

theorem cov699 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439327693/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719671657/655360000 : ℝ) with hb | hb
  · exact ival (1439327693/1310720000 : ℝ) (719671657/655360000 : ℝ) (3966343731/1310720000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov700 hρ hρr (by linarith) hc

theorem cov698 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179914009/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439327693/1310720000 : ℝ) with hb | hb
  · exact ival (179914009/163840000 : ℝ) (1439327693/1310720000 : ℝ) (495794919/163840000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov699 hρ hρr (by linarith) hc

theorem cov697 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439296451/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179914009/163840000 : ℝ) with hb | hb
  · exact ival (1439296451/1310720000 : ℝ) (179914009/163840000 : ℝ) (3966374973/1310720000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov698 hρ hρr (by linarith) hc

theorem cov696 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143928083/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439296451/1310720000 : ℝ) with hb | hb
  · exact ival (143928083/131072000 : ℝ) (1439296451/1310720000 : ℝ) (1983195297/655360000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov697 hρ hρr (by linarith) hc

theorem cov695 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439265209/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143928083/131072000 : ℝ) with hb | hb
  · exact ival (1439265209/1310720000 : ℝ) (143928083/131072000 : ℝ) (793281243/262144000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov696 hρ hρr (by linarith) hc

theorem cov694 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359812397/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439265209/1310720000 : ℝ) with hb | hb
  · exact ival (359812397/327680000 : ℝ) (1439265209/1310720000 : ℝ) (991605459/327680000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov695 hρ hρr (by linarith) hc

theorem cov693 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439233967/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359812397/327680000 : ℝ) with hb | hb
  · exact ival (1439233967/1310720000 : ℝ) (359812397/327680000 : ℝ) (3966437457/1310720000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov694 hρ hρr (by linarith) hc

theorem cov692 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719609173/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439233967/1310720000 : ℝ) with hb | hb
  · exact ival (719609173/655360000 : ℝ) (1439233967/1310720000 : ℝ) (1983226539/655360000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov693 hρ hρr (by linarith) hc

theorem cov691 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57568109/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719609173/655360000 : ℝ) with hb | hb
  · exact ival (57568109/52428800 : ℝ) (719609173/655360000 : ℝ) (3966468699/1310720000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov692 hρ hρr (by linarith) hc

theorem cov690 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44974597/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57568109/52428800 : ℝ) with hb | hb
  · exact ival (44974597/40960000 : ℝ) (57568109/52428800 : ℝ) (24790527/8192000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov691 hρ hρr (by linarith) hc

theorem cov689 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439171483/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44974597/40960000 : ℝ) with hb | hb
  · exact ival (1439171483/1310720000 : ℝ) (44974597/40960000 : ℝ) (3966499941/1310720000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov690 hρ hρr (by linarith) hc

theorem cov688 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719577931/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439171483/1310720000 : ℝ) with hb | hb
  · exact ival (719577931/655360000 : ℝ) (1439171483/1310720000 : ℝ) (1983257781/655360000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov689 hρ hρr (by linarith) hc

theorem cov687 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439140241/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719577931/655360000 : ℝ) with hb | hb
  · exact ival (1439140241/1310720000 : ℝ) (719577931/655360000 : ℝ) (3966531183/1310720000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov688 hρ hρr (by linarith) hc

theorem cov686 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71956231/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439140241/1310720000 : ℝ) with hb | hb
  · exact ival (71956231/65536000 : ℝ) (1439140241/1310720000 : ℝ) (991636701/327680000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov687 hρ hρr (by linarith) hc

theorem cov685 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439108999/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71956231/65536000 : ℝ) with hb | hb
  · exact ival (1439108999/1310720000 : ℝ) (71956231/65536000 : ℝ) (158662497/52428800 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov686 hρ hρr (by linarith) hc

theorem cov684 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719546689/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439108999/1310720000 : ℝ) with hb | hb
  · exact ival (719546689/655360000 : ℝ) (1439108999/1310720000 : ℝ) (1983289023/655360000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov685 hρ hρr (by linarith) hc

theorem cov683 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439077757/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719546689/655360000 : ℝ) with hb | hb
  · exact ival (1439077757/1310720000 : ℝ) (719546689/655360000 : ℝ) (3966593667/1310720000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov684 hρ hρr (by linarith) hc

theorem cov682 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179882767/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439077757/1310720000 : ℝ) with hb | hb
  · exact ival (179882767/163840000 : ℝ) (1439077757/1310720000 : ℝ) (495826161/163840000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov683 hρ hρr (by linarith) hc

theorem cov681 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287809303/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179882767/163840000 : ℝ) with hb | hb
  · exact ival (287809303/262144000 : ℝ) (179882767/163840000 : ℝ) (3966624909/1310720000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov682 hρ hρr (by linarith) hc

theorem cov680 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719515447/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287809303/262144000 : ℝ) with hb | hb
  · exact ival (719515447/655360000 : ℝ) (287809303/262144000 : ℝ) (396664053/131072000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov681 hρ hρr (by linarith) hc

theorem cov679 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1439015273/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719515447/655360000 : ℝ) with hb | hb
  · exact ival (1439015273/1310720000 : ℝ) (719515447/655360000 : ℝ) (3966656151/1310720000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov680 hρ hρr (by linarith) hc

theorem cov678 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359749913/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1439015273/1310720000 : ℝ) with hb | hb
  · exact ival (359749913/327680000 : ℝ) (1439015273/1310720000 : ℝ) (991667943/327680000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov679 hρ hρr (by linarith) hc

theorem cov677 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438984031/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359749913/327680000 : ℝ) with hb | hb
  · exact ival (1438984031/1310720000 : ℝ) (359749913/327680000 : ℝ) (3966687393/1310720000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov678 hρ hρr (by linarith) hc

theorem cov676 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143896841/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438984031/1310720000 : ℝ) with hb | hb
  · exact ival (143896841/131072000 : ℝ) (1438984031/1310720000 : ℝ) (1983351507/655360000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov677 hρ hρr (by linarith) hc

theorem cov675 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438952789/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143896841/131072000 : ℝ) with hb | hb
  · exact ival (1438952789/1310720000 : ℝ) (143896841/131072000 : ℝ) (793343727/262144000 : ℝ) (281/256 : ℝ) (1549/512 : ℝ) (931772249/10000000000 : ℝ) (11070402149/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg47.1 (by norm_num) (by norm_num)
  · exact cov676 hρ hρr (by linarith) hc

theorem cov674 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89933573/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438952789/1310720000 : ℝ) with hb | hb
  · exact ival (89933573/81920000 : ℝ) (1438952789/1310720000 : ℝ) (247920891/81920000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov675 hρ hρr (by linarith) hc

theorem cov673 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438921547/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89933573/81920000 : ℝ) with hb | hb
  · exact ival (1438921547/1310720000 : ℝ) (89933573/81920000 : ℝ) (3966749877/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov674 hρ hρr (by linarith) hc

theorem cov672 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719452963/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438921547/1310720000 : ℝ) with hb | hb
  · exact ival (719452963/655360000 : ℝ) (1438921547/1310720000 : ℝ) (1983382749/655360000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov673 hρ hρr (by linarith) hc

theorem cov671 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287778061/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719452963/655360000 : ℝ) with hb | hb
  · exact ival (287778061/262144000 : ℝ) (719452963/655360000 : ℝ) (3966781119/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov672 hρ hρr (by linarith) hc

theorem cov670 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359718671/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287778061/262144000 : ℝ) with hb | hb
  · exact ival (359718671/327680000 : ℝ) (287778061/262144000 : ℝ) (198339837/65536000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov671 hρ hρr (by linarith) hc

theorem cov669 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438859063/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359718671/327680000 : ℝ) with hb | hb
  · exact ival (1438859063/1310720000 : ℝ) (359718671/327680000 : ℝ) (3966812361/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov670 hρ hρr (by linarith) hc

theorem cov668 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719421721/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438859063/1310720000 : ℝ) with hb | hb
  · exact ival (719421721/655360000 : ℝ) (1438859063/1310720000 : ℝ) (1983413991/655360000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov669 hρ hρr (by linarith) hc

theorem cov667 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438827821/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719421721/655360000 : ℝ) with hb | hb
  · exact ival (1438827821/1310720000 : ℝ) (719421721/655360000 : ℝ) (3966843603/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov668 hρ hρr (by linarith) hc

theorem cov666 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7194061/6553600 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438827821/1310720000 : ℝ) with hb | hb
  · exact ival (7194061/6553600 : ℝ) (1438827821/1310720000 : ℝ) (495857403/163840000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov667 hρ hρr (by linarith) hc

theorem cov665 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438796579/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7194061/6553600 : ℝ) with hb | hb
  · exact ival (1438796579/1310720000 : ℝ) (7194061/6553600 : ℝ) (793374969/262144000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov666 hρ hρr (by linarith) hc

theorem cov664 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719390479/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438796579/1310720000 : ℝ) with hb | hb
  · exact ival (719390479/655360000 : ℝ) (1438796579/1310720000 : ℝ) (1983445233/655360000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov665 hρ hρr (by linarith) hc

theorem cov663 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438765337/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719390479/655360000 : ℝ) with hb | hb
  · exact ival (1438765337/1310720000 : ℝ) (719390479/655360000 : ℝ) (3966906087/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov664 hρ hρr (by linarith) hc

theorem cov662 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359687429/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438765337/1310720000 : ℝ) with hb | hb
  · exact ival (359687429/327680000 : ℝ) (1438765337/1310720000 : ℝ) (991730427/327680000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov663 hρ hρr (by linarith) hc

theorem cov661 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287746819/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359687429/327680000 : ℝ) with hb | hb
  · exact ival (287746819/262144000 : ℝ) (359687429/327680000 : ℝ) (3966937329/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov662 hρ hρr (by linarith) hc

theorem cov660 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719359237/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287746819/262144000 : ℝ) with hb | hb
  · exact ival (719359237/655360000 : ℝ) (287746819/262144000 : ℝ) (79339059/26214400 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov661 hρ hρr (by linarith) hc

theorem cov659 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438702853/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719359237/655360000 : ℝ) with hb | hb
  · exact ival (1438702853/1310720000 : ℝ) (719359237/655360000 : ℝ) (3966968571/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov660 hρ hρr (by linarith) hc

theorem cov658 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (175621/160000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438702853/1310720000 : ℝ) with hb | hb
  · exact ival (175621/160000 : ℝ) (1438702853/1310720000 : ℝ) (484251/160000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov659 hρ hρr (by linarith) hc

theorem cov657 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438671611/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (175621/160000 : ℝ) with hb | hb
  · exact ival (1438671611/1310720000 : ℝ) (175621/160000 : ℝ) (3966999813/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov658 hρ hρr (by linarith) hc

theorem cov656 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143865599/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438671611/1310720000 : ℝ) with hb | hb
  · exact ival (143865599/131072000 : ℝ) (1438671611/1310720000 : ℝ) (1983507717/655360000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov657 hρ hρr (by linarith) hc

theorem cov655 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438640369/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143865599/131072000 : ℝ) with hb | hb
  · exact ival (1438640369/1310720000 : ℝ) (143865599/131072000 : ℝ) (793406211/262144000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov656 hρ hρr (by linarith) hc

theorem cov654 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359656187/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438640369/1310720000 : ℝ) with hb | hb
  · exact ival (359656187/327680000 : ℝ) (1438640369/1310720000 : ℝ) (991761669/327680000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov655 hρ hρr (by linarith) hc

theorem cov653 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438609127/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359656187/327680000 : ℝ) with hb | hb
  · exact ival (1438609127/1310720000 : ℝ) (359656187/327680000 : ℝ) (3967062297/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov654 hρ hρr (by linarith) hc

theorem cov652 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719296753/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438609127/1310720000 : ℝ) with hb | hb
  · exact ival (719296753/655360000 : ℝ) (1438609127/1310720000 : ℝ) (1983538959/655360000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov653 hρ hρr (by linarith) hc

theorem cov651 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287715577/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719296753/655360000 : ℝ) with hb | hb
  · exact ival (287715577/262144000 : ℝ) (719296753/655360000 : ℝ) (3967093539/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov652 hρ hρr (by linarith) hc

theorem cov650 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179820283/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287715577/262144000 : ℝ) with hb | hb
  · exact ival (179820283/163840000 : ℝ) (287715577/262144000 : ℝ) (99177729/32768000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov651 hρ hρr (by linarith) hc

theorem cov649 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438546643/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179820283/163840000 : ℝ) with hb | hb
  · exact ival (1438546643/1310720000 : ℝ) (179820283/163840000 : ℝ) (3967124781/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov650 hρ hρr (by linarith) hc

theorem cov648 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719265511/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438546643/1310720000 : ℝ) with hb | hb
  · exact ival (719265511/655360000 : ℝ) (1438546643/1310720000 : ℝ) (1983570201/655360000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov649 hρ hρr (by linarith) hc

theorem cov647 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438515401/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719265511/655360000 : ℝ) with hb | hb
  · exact ival (1438515401/1310720000 : ℝ) (719265511/655360000 : ℝ) (3967156023/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov648 hρ hρr (by linarith) hc

theorem cov646 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71924989/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438515401/1310720000 : ℝ) with hb | hb
  · exact ival (71924989/65536000 : ℝ) (1438515401/1310720000 : ℝ) (991792911/327680000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov647 hρ hρr (by linarith) hc

theorem cov645 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438484159/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71924989/65536000 : ℝ) with hb | hb
  · exact ival (1438484159/1310720000 : ℝ) (71924989/65536000 : ℝ) (793437453/262144000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov646 hρ hρr (by linarith) hc

theorem cov644 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719234269/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438484159/1310720000 : ℝ) with hb | hb
  · exact ival (719234269/655360000 : ℝ) (1438484159/1310720000 : ℝ) (1983601443/655360000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov645 hρ hρr (by linarith) hc

theorem cov643 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438452917/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719234269/655360000 : ℝ) with hb | hb
  · exact ival (1438452917/1310720000 : ℝ) (719234269/655360000 : ℝ) (3967218507/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov644 hρ hρr (by linarith) hc

theorem cov642 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89902331/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438452917/1310720000 : ℝ) with hb | hb
  · exact ival (89902331/81920000 : ℝ) (1438452917/1310720000 : ℝ) (247952133/81920000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov643 hρ hρr (by linarith) hc

theorem cov641 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57536867/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89902331/81920000 : ℝ) with hb | hb
  · exact ival (57536867/52428800 : ℝ) (89902331/81920000 : ℝ) (3967249749/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov642 hρ hρr (by linarith) hc

theorem cov640 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719203027/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57536867/52428800 : ℝ) with hb | hb
  · exact ival (719203027/655360000 : ℝ) (57536867/52428800 : ℝ) (396726537/131072000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov641 hρ hρr (by linarith) hc

theorem cov639 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438390433/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719203027/655360000 : ℝ) with hb | hb
  · exact ival (1438390433/1310720000 : ℝ) (719203027/655360000 : ℝ) (3967280991/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov640 hρ hρr (by linarith) hc

theorem cov638 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359593703/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438390433/1310720000 : ℝ) with hb | hb
  · exact ival (359593703/327680000 : ℝ) (1438390433/1310720000 : ℝ) (991824153/327680000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov639 hρ hρr (by linarith) hc

theorem cov637 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438359191/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359593703/327680000 : ℝ) with hb | hb
  · exact ival (1438359191/1310720000 : ℝ) (359593703/327680000 : ℝ) (3967312233/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov638 hρ hρr (by linarith) hc

theorem cov636 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143834357/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438359191/1310720000 : ℝ) with hb | hb
  · exact ival (143834357/131072000 : ℝ) (1438359191/1310720000 : ℝ) (1983663927/655360000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov637 hρ hρr (by linarith) hc

theorem cov635 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438327949/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143834357/131072000 : ℝ) with hb | hb
  · exact ival (1438327949/1310720000 : ℝ) (143834357/131072000 : ℝ) (158693739/52428800 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov636 hρ hρr (by linarith) hc

theorem cov634 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179789041/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438327949/1310720000 : ℝ) with hb | hb
  · exact ival (179789041/163840000 : ℝ) (1438327949/1310720000 : ℝ) (495919887/163840000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov635 hρ hρr (by linarith) hc

theorem cov633 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438296707/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179789041/163840000 : ℝ) with hb | hb
  · exact ival (1438296707/1310720000 : ℝ) (179789041/163840000 : ℝ) (3967374717/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov634 hρ hρr (by linarith) hc

theorem cov632 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719140543/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438296707/1310720000 : ℝ) with hb | hb
  · exact ival (719140543/655360000 : ℝ) (1438296707/1310720000 : ℝ) (1983695169/655360000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov633 hρ hρr (by linarith) hc

theorem cov631 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287653093/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719140543/655360000 : ℝ) with hb | hb
  · exact ival (287653093/262144000 : ℝ) (719140543/655360000 : ℝ) (3967405959/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov632 hρ hρr (by linarith) hc

theorem cov630 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359562461/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287653093/262144000 : ℝ) with hb | hb
  · exact ival (359562461/327680000 : ℝ) (287653093/262144000 : ℝ) (198371079/65536000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov631 hρ hρr (by linarith) hc

theorem cov629 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438234223/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359562461/327680000 : ℝ) with hb | hb
  · exact ival (1438234223/1310720000 : ℝ) (359562461/327680000 : ℝ) (3967437201/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov630 hρ hρr (by linarith) hc

theorem cov628 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719109301/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438234223/1310720000 : ℝ) with hb | hb
  · exact ival (719109301/655360000 : ℝ) (1438234223/1310720000 : ℝ) (1983726411/655360000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov629 hρ hρr (by linarith) hc

theorem cov627 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438202981/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719109301/655360000 : ℝ) with hb | hb
  · exact ival (1438202981/1310720000 : ℝ) (719109301/655360000 : ℝ) (3967468443/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov628 hρ hρr (by linarith) hc

theorem cov626 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8988671/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438202981/1310720000 : ℝ) with hb | hb
  · exact ival (8988671/8192000 : ℝ) (1438202981/1310720000 : ℝ) (123983877/40960000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov627 hρ hρr (by linarith) hc

theorem cov625 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438171739/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8988671/8192000 : ℝ) with hb | hb
  · exact ival (1438171739/1310720000 : ℝ) (8988671/8192000 : ℝ) (793499937/262144000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov626 hρ hρr (by linarith) hc

theorem cov624 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719078059/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438171739/1310720000 : ℝ) with hb | hb
  · exact ival (719078059/655360000 : ℝ) (1438171739/1310720000 : ℝ) (1983757653/655360000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov625 hρ hρr (by linarith) hc

theorem cov623 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438140497/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719078059/655360000 : ℝ) with hb | hb
  · exact ival (1438140497/1310720000 : ℝ) (719078059/655360000 : ℝ) (3967530927/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov624 hρ hρr (by linarith) hc

theorem cov622 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359531219/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438140497/1310720000 : ℝ) with hb | hb
  · exact ival (359531219/327680000 : ℝ) (1438140497/1310720000 : ℝ) (991886637/327680000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov623 hρ hρr (by linarith) hc

theorem cov621 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287621851/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359531219/327680000 : ℝ) with hb | hb
  · exact ival (287621851/262144000 : ℝ) (359531219/327680000 : ℝ) (3967562169/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov622 hρ hρr (by linarith) hc

theorem cov620 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (719046817/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287621851/262144000 : ℝ) with hb | hb
  · exact ival (719046817/655360000 : ℝ) (287621851/262144000 : ℝ) (396757779/131072000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov621 hρ hρr (by linarith) hc

theorem cov619 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438078013/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (719046817/655360000 : ℝ) with hb | hb
  · exact ival (1438078013/1310720000 : ℝ) (719046817/655360000 : ℝ) (3967593411/1310720000 : ℝ) (281/256 : ℝ) (775/256 : ℝ) (931772249/10000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov620 hρ hρr (by linarith) hc

theorem cov618 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179757799/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438078013/1310720000 : ℝ) with hb | hb
  · exact ival (179757799/163840000 : ℝ) (1438078013/1310720000 : ℝ) (495951129/163840000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov619 hρ hρr (by linarith) hc

theorem cov617 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438046771/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179757799/163840000 : ℝ) with hb | hb
  · exact ival (1438046771/1310720000 : ℝ) (179757799/163840000 : ℝ) (3967624653/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov618 hρ hρr (by linarith) hc

theorem cov616 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28760623/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438046771/1310720000 : ℝ) with hb | hb
  · exact ival (28760623/26214400 : ℝ) (1438046771/1310720000 : ℝ) (1983820137/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov617 hρ hρr (by linarith) hc

theorem cov615 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1438015529/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28760623/26214400 : ℝ) with hb | hb
  · exact ival (1438015529/1310720000 : ℝ) (28760623/26214400 : ℝ) (793531179/262144000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov616 hρ hρr (by linarith) hc

theorem cov614 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359499977/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1438015529/1310720000 : ℝ) with hb | hb
  · exact ival (359499977/327680000 : ℝ) (1438015529/1310720000 : ℝ) (991917879/327680000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov615 hρ hρr (by linarith) hc

theorem cov613 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437984287/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359499977/327680000 : ℝ) with hb | hb
  · exact ival (1437984287/1310720000 : ℝ) (359499977/327680000 : ℝ) (3967687137/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov614 hρ hρr (by linarith) hc

theorem cov612 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718984333/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437984287/1310720000 : ℝ) with hb | hb
  · exact ival (718984333/655360000 : ℝ) (1437984287/1310720000 : ℝ) (1983851379/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov613 hρ hρr (by linarith) hc

theorem cov611 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287590609/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718984333/655360000 : ℝ) with hb | hb
  · exact ival (287590609/262144000 : ℝ) (718984333/655360000 : ℝ) (3967718379/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov612 hρ hρr (by linarith) hc

theorem cov610 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89871089/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287590609/262144000 : ℝ) with hb | hb
  · exact ival (89871089/81920000 : ℝ) (287590609/262144000 : ℝ) (1983867/655360 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov611 hρ hρr (by linarith) hc

theorem cov609 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437921803/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89871089/81920000 : ℝ) with hb | hb
  · exact ival (1437921803/1310720000 : ℝ) (89871089/81920000 : ℝ) (3967749621/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov610 hρ hρr (by linarith) hc

theorem cov608 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718953091/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437921803/1310720000 : ℝ) with hb | hb
  · exact ival (718953091/655360000 : ℝ) (1437921803/1310720000 : ℝ) (1983882621/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov609 hρ hρr (by linarith) hc

theorem cov607 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437890561/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718953091/655360000 : ℝ) with hb | hb
  · exact ival (1437890561/1310720000 : ℝ) (718953091/655360000 : ℝ) (3967780863/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov608 hρ hρr (by linarith) hc

theorem cov606 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71893747/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437890561/1310720000 : ℝ) with hb | hb
  · exact ival (71893747/65536000 : ℝ) (1437890561/1310720000 : ℝ) (991949121/327680000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov607 hρ hρr (by linarith) hc

theorem cov605 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437859319/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71893747/65536000 : ℝ) with hb | hb
  · exact ival (1437859319/1310720000 : ℝ) (71893747/65536000 : ℝ) (793562421/262144000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov606 hρ hρr (by linarith) hc

theorem cov604 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718921849/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437859319/1310720000 : ℝ) with hb | hb
  · exact ival (718921849/655360000 : ℝ) (1437859319/1310720000 : ℝ) (1983913863/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov605 hρ hρr (by linarith) hc

theorem cov603 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437828077/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718921849/655360000 : ℝ) with hb | hb
  · exact ival (1437828077/1310720000 : ℝ) (718921849/655360000 : ℝ) (3967843347/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov604 hρ hρr (by linarith) hc

theorem cov602 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179726557/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437828077/1310720000 : ℝ) with hb | hb
  · exact ival (179726557/163840000 : ℝ) (1437828077/1310720000 : ℝ) (495982371/163840000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov603 hρ hρr (by linarith) hc

theorem cov601 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287559367/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179726557/163840000 : ℝ) with hb | hb
  · exact ival (287559367/262144000 : ℝ) (179726557/163840000 : ℝ) (3967874589/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov602 hρ hρr (by linarith) hc

theorem cov600 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718890607/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287559367/262144000 : ℝ) with hb | hb
  · exact ival (718890607/655360000 : ℝ) (287559367/262144000 : ℝ) (396789021/131072000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov601 hρ hρr (by linarith) hc

theorem cov599 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437765593/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718890607/655360000 : ℝ) with hb | hb
  · exact ival (1437765593/1310720000 : ℝ) (718890607/655360000 : ℝ) (3967905831/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov600 hρ hρr (by linarith) hc

theorem cov598 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359437493/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437765593/1310720000 : ℝ) with hb | hb
  · exact ival (359437493/327680000 : ℝ) (1437765593/1310720000 : ℝ) (991980363/327680000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov599 hρ hρr (by linarith) hc

theorem cov597 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437734351/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359437493/327680000 : ℝ) with hb | hb
  · exact ival (1437734351/1310720000 : ℝ) (359437493/327680000 : ℝ) (3967937073/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov598 hρ hρr (by linarith) hc

theorem cov596 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143771873/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437734351/1310720000 : ℝ) with hb | hb
  · exact ival (143771873/131072000 : ℝ) (1437734351/1310720000 : ℝ) (1983976347/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov597 hρ hρr (by linarith) hc

theorem cov595 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437703109/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143771873/131072000 : ℝ) with hb | hb
  · exact ival (1437703109/1310720000 : ℝ) (143771873/131072000 : ℝ) (793593663/262144000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov596 hρ hρr (by linarith) hc

theorem cov594 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22463867/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437703109/1310720000 : ℝ) with hb | hb
  · exact ival (22463867/20480000 : ℝ) (1437703109/1310720000 : ℝ) (61999749/20480000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov595 hρ hρr (by linarith) hc

theorem cov593 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437671867/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22463867/20480000 : ℝ) with hb | hb
  · exact ival (1437671867/1310720000 : ℝ) (22463867/20480000 : ℝ) (3967999557/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov594 hρ hρr (by linarith) hc

theorem cov592 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718828123/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437671867/1310720000 : ℝ) with hb | hb
  · exact ival (718828123/655360000 : ℝ) (1437671867/1310720000 : ℝ) (1984007589/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov593 hρ hρr (by linarith) hc

theorem cov591 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2300225/2097152 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718828123/655360000 : ℝ) with hb | hb
  · exact ival (2300225/2097152 : ℝ) (718828123/655360000 : ℝ) (3968030799/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov592 hρ hρr (by linarith) hc

theorem cov590 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359406251/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2300225/2097152 : ℝ) with hb | hb
  · exact ival (359406251/327680000 : ℝ) (2300225/2097152 : ℝ) (198402321/65536000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov591 hρ hρr (by linarith) hc

theorem cov589 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437609383/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359406251/327680000 : ℝ) with hb | hb
  · exact ival (1437609383/1310720000 : ℝ) (359406251/327680000 : ℝ) (3968062041/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov590 hρ hρr (by linarith) hc

theorem cov588 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718796881/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437609383/1310720000 : ℝ) with hb | hb
  · exact ival (718796881/655360000 : ℝ) (1437609383/1310720000 : ℝ) (1984038831/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov589 hρ hρr (by linarith) hc

theorem cov587 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437578141/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718796881/655360000 : ℝ) with hb | hb
  · exact ival (1437578141/1310720000 : ℝ) (718796881/655360000 : ℝ) (3968093283/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov588 hρ hρr (by linarith) hc

theorem cov586 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35939063/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437578141/1310720000 : ℝ) with hb | hb
  · exact ival (35939063/32768000 : ℝ) (1437578141/1310720000 : ℝ) (496013613/163840000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov587 hρ hρr (by linarith) hc

theorem cov585 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437546899/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35939063/32768000 : ℝ) with hb | hb
  · exact ival (1437546899/1310720000 : ℝ) (35939063/32768000 : ℝ) (158724981/52428800 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov586 hρ hρr (by linarith) hc

theorem cov584 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718765639/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437546899/1310720000 : ℝ) with hb | hb
  · exact ival (718765639/655360000 : ℝ) (1437546899/1310720000 : ℝ) (1984070073/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov585 hρ hρr (by linarith) hc

theorem cov583 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437515657/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718765639/655360000 : ℝ) with hb | hb
  · exact ival (1437515657/1310720000 : ℝ) (718765639/655360000 : ℝ) (3968155767/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov584 hρ hρr (by linarith) hc

theorem cov582 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359375009/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437515657/1310720000 : ℝ) with hb | hb
  · exact ival (359375009/327680000 : ℝ) (1437515657/1310720000 : ℝ) (992042847/327680000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov583 hρ hρr (by linarith) hc

theorem cov581 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287496883/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359375009/327680000 : ℝ) with hb | hb
  · exact ival (287496883/262144000 : ℝ) (359375009/327680000 : ℝ) (3968187009/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov582 hρ hρr (by linarith) hc

theorem cov580 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718734397/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287496883/262144000 : ℝ) with hb | hb
  · exact ival (718734397/655360000 : ℝ) (287496883/262144000 : ℝ) (396820263/131072000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov581 hρ hρr (by linarith) hc

theorem cov579 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437453173/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718734397/655360000 : ℝ) with hb | hb
  · exact ival (1437453173/1310720000 : ℝ) (718734397/655360000 : ℝ) (3968218251/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov580 hρ hρr (by linarith) hc

theorem cov578 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89839847/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437453173/1310720000 : ℝ) with hb | hb
  · exact ival (89839847/81920000 : ℝ) (1437453173/1310720000 : ℝ) (248014617/81920000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov579 hρ hρr (by linarith) hc

theorem cov577 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437421931/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89839847/81920000 : ℝ) with hb | hb
  · exact ival (1437421931/1310720000 : ℝ) (89839847/81920000 : ℝ) (3968249493/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov578 hρ hρr (by linarith) hc

theorem cov576 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143740631/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437421931/1310720000 : ℝ) with hb | hb
  · exact ival (143740631/131072000 : ℝ) (1437421931/1310720000 : ℝ) (1984132557/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov577 hρ hρr (by linarith) hc

theorem cov575 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437390689/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143740631/131072000 : ℝ) with hb | hb
  · exact ival (1437390689/1310720000 : ℝ) (143740631/131072000 : ℝ) (793656147/262144000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov576 hρ hρr (by linarith) hc

theorem cov574 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359343767/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437390689/1310720000 : ℝ) with hb | hb
  · exact ival (359343767/327680000 : ℝ) (1437390689/1310720000 : ℝ) (992074089/327680000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov575 hρ hρr (by linarith) hc

theorem cov573 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437359447/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359343767/327680000 : ℝ) with hb | hb
  · exact ival (1437359447/1310720000 : ℝ) (359343767/327680000 : ℝ) (3968311977/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov574 hρ hρr (by linarith) hc

theorem cov572 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718671913/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437359447/1310720000 : ℝ) with hb | hb
  · exact ival (718671913/655360000 : ℝ) (1437359447/1310720000 : ℝ) (1984163799/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov573 hρ hρr (by linarith) hc

theorem cov571 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287465641/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718671913/655360000 : ℝ) with hb | hb
  · exact ival (287465641/262144000 : ℝ) (718671913/655360000 : ℝ) (3968343219/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov572 hρ hρr (by linarith) hc

theorem cov570 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179664073/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287465641/262144000 : ℝ) with hb | hb
  · exact ival (179664073/163840000 : ℝ) (287465641/262144000 : ℝ) (99208971/32768000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov571 hρ hρr (by linarith) hc

theorem cov569 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437296963/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179664073/163840000 : ℝ) with hb | hb
  · exact ival (1437296963/1310720000 : ℝ) (179664073/163840000 : ℝ) (3968374461/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov570 hρ hρr (by linarith) hc

theorem cov568 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718640671/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437296963/1310720000 : ℝ) with hb | hb
  · exact ival (718640671/655360000 : ℝ) (1437296963/1310720000 : ℝ) (1984195041/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov569 hρ hρr (by linarith) hc

theorem cov567 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437265721/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718640671/655360000 : ℝ) with hb | hb
  · exact ival (1437265721/1310720000 : ℝ) (718640671/655360000 : ℝ) (3968405703/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov568 hρ hρr (by linarith) hc

theorem cov566 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14372501/13107200 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437265721/1310720000 : ℝ) with hb | hb
  · exact ival (14372501/13107200 : ℝ) (1437265721/1310720000 : ℝ) (992105331/327680000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov567 hρ hρr (by linarith) hc

theorem cov565 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437234479/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14372501/13107200 : ℝ) with hb | hb
  · exact ival (1437234479/1310720000 : ℝ) (14372501/13107200 : ℝ) (793687389/262144000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov566 hρ hρr (by linarith) hc

theorem cov564 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718609429/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437234479/1310720000 : ℝ) with hb | hb
  · exact ival (718609429/655360000 : ℝ) (1437234479/1310720000 : ℝ) (1984226283/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov565 hρ hρr (by linarith) hc

theorem cov563 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437203237/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718609429/655360000 : ℝ) with hb | hb
  · exact ival (1437203237/1310720000 : ℝ) (718609429/655360000 : ℝ) (3968468187/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov564 hρ hρr (by linarith) hc

theorem cov562 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44912113/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437203237/1310720000 : ℝ) with hb | hb
  · exact ival (44912113/40960000 : ℝ) (1437203237/1310720000 : ℝ) (124015119/40960000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov563 hρ hρr (by linarith) hc

theorem cov561 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287434399/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44912113/40960000 : ℝ) with hb | hb
  · exact ival (287434399/262144000 : ℝ) (44912113/40960000 : ℝ) (3968499429/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov562 hρ hρr (by linarith) hc

theorem cov560 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718578187/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287434399/262144000 : ℝ) with hb | hb
  · exact ival (718578187/655360000 : ℝ) (287434399/262144000 : ℝ) (79370301/26214400 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov561 hρ hρr (by linarith) hc

theorem cov559 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437140753/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718578187/655360000 : ℝ) with hb | hb
  · exact ival (1437140753/1310720000 : ℝ) (718578187/655360000 : ℝ) (3968530671/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov560 hρ hρr (by linarith) hc

theorem cov558 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359281283/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437140753/1310720000 : ℝ) with hb | hb
  · exact ival (359281283/327680000 : ℝ) (1437140753/1310720000 : ℝ) (992136573/327680000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov559 hρ hρr (by linarith) hc

theorem cov557 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437109511/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359281283/327680000 : ℝ) with hb | hb
  · exact ival (1437109511/1310720000 : ℝ) (359281283/327680000 : ℝ) (3968561913/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov558 hρ hρr (by linarith) hc

theorem cov556 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143709389/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437109511/1310720000 : ℝ) with hb | hb
  · exact ival (143709389/131072000 : ℝ) (1437109511/1310720000 : ℝ) (1984288767/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov557 hρ hρr (by linarith) hc

theorem cov555 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437078269/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143709389/131072000 : ℝ) with hb | hb
  · exact ival (1437078269/1310720000 : ℝ) (143709389/131072000 : ℝ) (793718631/262144000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov556 hρ hρr (by linarith) hc

theorem cov554 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179632831/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437078269/1310720000 : ℝ) with hb | hb
  · exact ival (179632831/163840000 : ℝ) (1437078269/1310720000 : ℝ) (496076097/163840000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov555 hρ hρr (by linarith) hc

theorem cov553 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1437047027/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179632831/163840000 : ℝ) with hb | hb
  · exact ival (1437047027/1310720000 : ℝ) (179632831/163840000 : ℝ) (3968624397/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov554 hρ hρr (by linarith) hc

theorem cov552 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718515703/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1437047027/1310720000 : ℝ) with hb | hb
  · exact ival (718515703/655360000 : ℝ) (1437047027/1310720000 : ℝ) (1984320009/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov553 hρ hρr (by linarith) hc

theorem cov551 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287403157/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718515703/655360000 : ℝ) with hb | hb
  · exact ival (287403157/262144000 : ℝ) (718515703/655360000 : ℝ) (3968655639/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov552 hρ hρr (by linarith) hc

theorem cov550 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359250041/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287403157/262144000 : ℝ) with hb | hb
  · exact ival (359250041/327680000 : ℝ) (287403157/262144000 : ℝ) (198433563/65536000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov551 hρ hρr (by linarith) hc

theorem cov549 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436984543/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359250041/327680000 : ℝ) with hb | hb
  · exact ival (1436984543/1310720000 : ℝ) (359250041/327680000 : ℝ) (3968686881/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov550 hρ hρr (by linarith) hc

theorem cov548 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718484461/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436984543/1310720000 : ℝ) with hb | hb
  · exact ival (718484461/655360000 : ℝ) (1436984543/1310720000 : ℝ) (1984351251/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov549 hρ hρr (by linarith) hc

theorem cov547 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436953301/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718484461/655360000 : ℝ) with hb | hb
  · exact ival (1436953301/1310720000 : ℝ) (718484461/655360000 : ℝ) (3968718123/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov548 hρ hρr (by linarith) hc

theorem cov546 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17961721/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436953301/1310720000 : ℝ) with hb | hb
  · exact ival (17961721/16384000 : ℝ) (1436953301/1310720000 : ℝ) (248045859/81920000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov547 hρ hρr (by linarith) hc

theorem cov545 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436922059/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17961721/16384000 : ℝ) with hb | hb
  · exact ival (1436922059/1310720000 : ℝ) (17961721/16384000 : ℝ) (793749873/262144000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov546 hρ hρr (by linarith) hc

theorem cov544 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718453219/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436922059/1310720000 : ℝ) with hb | hb
  · exact ival (718453219/655360000 : ℝ) (1436922059/1310720000 : ℝ) (1984382493/655360000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov545 hρ hρr (by linarith) hc

theorem cov543 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436890817/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718453219/655360000 : ℝ) with hb | hb
  · exact ival (1436890817/1310720000 : ℝ) (718453219/655360000 : ℝ) (3968780607/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov544 hρ hρr (by linarith) hc

theorem cov542 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359218799/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436890817/1310720000 : ℝ) with hb | hb
  · exact ival (359218799/327680000 : ℝ) (1436890817/1310720000 : ℝ) (992199057/327680000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov543 hρ hρr (by linarith) hc

theorem cov541 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57474383/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359218799/327680000 : ℝ) with hb | hb
  · exact ival (57474383/52428800 : ℝ) (359218799/327680000 : ℝ) (3968811849/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov542 hρ hρr (by linarith) hc

theorem cov540 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718421977/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57474383/52428800 : ℝ) with hb | hb
  · exact ival (718421977/655360000 : ℝ) (57474383/52428800 : ℝ) (396882747/131072000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov541 hρ hρr (by linarith) hc

theorem cov539 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436828333/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718421977/655360000 : ℝ) with hb | hb
  · exact ival (1436828333/1310720000 : ℝ) (718421977/655360000 : ℝ) (3968843091/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov540 hρ hρr (by linarith) hc

theorem cov538 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179601589/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436828333/1310720000 : ℝ) with hb | hb
  · exact ival (179601589/163840000 : ℝ) (1436828333/1310720000 : ℝ) (496107339/163840000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov539 hρ hρr (by linarith) hc

theorem cov537 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436797091/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179601589/163840000 : ℝ) with hb | hb
  · exact ival (1436797091/1310720000 : ℝ) (179601589/163840000 : ℝ) (3968874333/1310720000 : ℝ) (1123/1024 : ℝ) (775/256 : ℝ) (230717873/2500000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg43.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov538 hρ hρr (by linarith) hc

theorem cov536 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143678147/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436797091/1310720000 : ℝ) with hb | hb
  · exact ival (143678147/131072000 : ℝ) (1436797091/1310720000 : ℝ) (1984444977/655360000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov537 hρ hρr (by linarith) hc

theorem cov535 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436765849/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143678147/131072000 : ℝ) with hb | hb
  · exact ival (1436765849/1310720000 : ℝ) (143678147/131072000 : ℝ) (158756223/52428800 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov536 hρ hρr (by linarith) hc

theorem cov534 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359187557/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436765849/1310720000 : ℝ) with hb | hb
  · exact ival (359187557/327680000 : ℝ) (1436765849/1310720000 : ℝ) (992230299/327680000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov535 hρ hρr (by linarith) hc

theorem cov533 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436734607/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359187557/327680000 : ℝ) with hb | hb
  · exact ival (1436734607/1310720000 : ℝ) (359187557/327680000 : ℝ) (3968936817/1310720000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov534 hρ hρr (by linarith) hc

theorem cov532 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718359493/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436734607/1310720000 : ℝ) with hb | hb
  · exact ival (718359493/655360000 : ℝ) (1436734607/1310720000 : ℝ) (1984476219/655360000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov533 hρ hρr (by linarith) hc

theorem cov531 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287340673/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718359493/655360000 : ℝ) with hb | hb
  · exact ival (287340673/262144000 : ℝ) (718359493/655360000 : ℝ) (3968968059/1310720000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov532 hρ hρr (by linarith) hc

theorem cov530 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11224123/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287340673/262144000 : ℝ) with hb | hb
  · exact ival (11224123/10240000 : ℝ) (287340673/262144000 : ℝ) (6201537/2048000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov531 hρ hρr (by linarith) hc

theorem cov529 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436672123/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11224123/10240000 : ℝ) with hb | hb
  · exact ival (1436672123/1310720000 : ℝ) (11224123/10240000 : ℝ) (3968999301/1310720000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov530 hρ hρr (by linarith) hc

theorem cov528 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718328251/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436672123/1310720000 : ℝ) with hb | hb
  · exact ival (718328251/655360000 : ℝ) (1436672123/1310720000 : ℝ) (1984507461/655360000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov529 hρ hρr (by linarith) hc

theorem cov527 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436640881/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718328251/655360000 : ℝ) with hb | hb
  · exact ival (1436640881/1310720000 : ℝ) (718328251/655360000 : ℝ) (3969030543/1310720000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov528 hρ hρr (by linarith) hc

theorem cov526 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71831263/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436640881/1310720000 : ℝ) with hb | hb
  · exact ival (71831263/65536000 : ℝ) (1436640881/1310720000 : ℝ) (992261541/327680000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov527 hρ hρr (by linarith) hc

theorem cov525 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436609639/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71831263/65536000 : ℝ) with hb | hb
  · exact ival (1436609639/1310720000 : ℝ) (71831263/65536000 : ℝ) (793812357/262144000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov526 hρ hρr (by linarith) hc

theorem cov524 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718297009/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436609639/1310720000 : ℝ) with hb | hb
  · exact ival (718297009/655360000 : ℝ) (1436609639/1310720000 : ℝ) (1984538703/655360000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov525 hρ hρr (by linarith) hc

theorem cov523 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436578397/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718297009/655360000 : ℝ) with hb | hb
  · exact ival (1436578397/1310720000 : ℝ) (718297009/655360000 : ℝ) (3969093027/1310720000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov524 hρ hρr (by linarith) hc

theorem cov522 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179570347/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436578397/1310720000 : ℝ) with hb | hb
  · exact ival (179570347/163840000 : ℝ) (1436578397/1310720000 : ℝ) (496138581/163840000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov523 hρ hρr (by linarith) hc

theorem cov521 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287309431/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179570347/163840000 : ℝ) with hb | hb
  · exact ival (287309431/262144000 : ℝ) (179570347/163840000 : ℝ) (3969124269/1310720000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov522 hρ hρr (by linarith) hc

theorem cov520 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718265767/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287309431/262144000 : ℝ) with hb | hb
  · exact ival (718265767/655360000 : ℝ) (287309431/262144000 : ℝ) (396913989/131072000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov521 hρ hρr (by linarith) hc

theorem cov519 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436515913/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718265767/655360000 : ℝ) with hb | hb
  · exact ival (1436515913/1310720000 : ℝ) (718265767/655360000 : ℝ) (3969155511/1310720000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov520 hρ hρr (by linarith) hc

theorem cov518 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359125073/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436515913/1310720000 : ℝ) with hb | hb
  · exact ival (359125073/327680000 : ℝ) (1436515913/1310720000 : ℝ) (992292783/327680000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov519 hρ hρr (by linarith) hc

theorem cov517 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436484671/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359125073/327680000 : ℝ) with hb | hb
  · exact ival (1436484671/1310720000 : ℝ) (359125073/327680000 : ℝ) (3969186753/1310720000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov518 hρ hρr (by linarith) hc

theorem cov516 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28729381/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436484671/1310720000 : ℝ) with hb | hb
  · exact ival (28729381/26214400 : ℝ) (1436484671/1310720000 : ℝ) (1984601187/655360000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov517 hρ hρr (by linarith) hc

theorem cov515 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436453429/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28729381/26214400 : ℝ) with hb | hb
  · exact ival (1436453429/1310720000 : ℝ) (28729381/26214400 : ℝ) (793843599/262144000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov516 hρ hρr (by linarith) hc

theorem cov514 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89777363/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436453429/1310720000 : ℝ) with hb | hb
  · exact ival (89777363/81920000 : ℝ) (1436453429/1310720000 : ℝ) (248077101/81920000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov515 hρ hρr (by linarith) hc

theorem cov513 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436422187/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89777363/81920000 : ℝ) with hb | hb
  · exact ival (1436422187/1310720000 : ℝ) (89777363/81920000 : ℝ) (3969249237/1310720000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov514 hρ hρr (by linarith) hc

theorem cov512 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718203283/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436422187/1310720000 : ℝ) with hb | hb
  · exact ival (718203283/655360000 : ℝ) (1436422187/1310720000 : ℝ) (1984632429/655360000 : ℝ) (561/512 : ℝ) (775/256 : ℝ) (456981403/5000000000 : ℝ) (2769213961/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg48.1 (by norm_num) (by norm_num)
  · exact cov513 hρ hρr (by linarith) hc

theorem cov511 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287278189/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718203283/655360000 : ℝ) with hb | hb
  · exact ival (287278189/262144000 : ℝ) (718203283/655360000 : ℝ) (3969280479/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov512 hρ hρr (by linarith) hc

theorem cov510 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359093831/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287278189/262144000 : ℝ) with hb | hb
  · exact ival (359093831/327680000 : ℝ) (287278189/262144000 : ℝ) (39692961/13107200 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov511 hρ hρr (by linarith) hc

theorem cov509 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436359703/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359093831/327680000 : ℝ) with hb | hb
  · exact ival (1436359703/1310720000 : ℝ) (359093831/327680000 : ℝ) (3969311721/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov510 hρ hρr (by linarith) hc

theorem cov508 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718172041/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436359703/1310720000 : ℝ) with hb | hb
  · exact ival (718172041/655360000 : ℝ) (1436359703/1310720000 : ℝ) (1984663671/655360000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov509 hρ hρr (by linarith) hc

theorem cov507 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436328461/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718172041/655360000 : ℝ) with hb | hb
  · exact ival (1436328461/1310720000 : ℝ) (718172041/655360000 : ℝ) (3969342963/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov508 hρ hρr (by linarith) hc

theorem cov506 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35907821/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436328461/1310720000 : ℝ) with hb | hb
  · exact ival (35907821/32768000 : ℝ) (1436328461/1310720000 : ℝ) (496169823/163840000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov507 hρ hρr (by linarith) hc

theorem cov505 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436297219/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35907821/32768000 : ℝ) with hb | hb
  · exact ival (1436297219/1310720000 : ℝ) (35907821/32768000 : ℝ) (793874841/262144000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov506 hρ hρr (by linarith) hc

theorem cov504 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718140799/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436297219/1310720000 : ℝ) with hb | hb
  · exact ival (718140799/655360000 : ℝ) (1436297219/1310720000 : ℝ) (1984694913/655360000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov505 hρ hρr (by linarith) hc

theorem cov503 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436265977/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718140799/655360000 : ℝ) with hb | hb
  · exact ival (1436265977/1310720000 : ℝ) (718140799/655360000 : ℝ) (3969405447/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov504 hρ hρr (by linarith) hc

theorem cov502 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359062589/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436265977/1310720000 : ℝ) with hb | hb
  · exact ival (359062589/327680000 : ℝ) (1436265977/1310720000 : ℝ) (992355267/327680000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov503 hρ hρr (by linarith) hc

theorem cov501 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287246947/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359062589/327680000 : ℝ) with hb | hb
  · exact ival (287246947/262144000 : ℝ) (359062589/327680000 : ℝ) (3969436689/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov502 hρ hρr (by linarith) hc

theorem cov500 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718109557/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287246947/262144000 : ℝ) with hb | hb
  · exact ival (718109557/655360000 : ℝ) (287246947/262144000 : ℝ) (396945231/131072000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov501 hρ hρr (by linarith) hc

theorem cov499 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436203493/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718109557/655360000 : ℝ) with hb | hb
  · exact ival (1436203493/1310720000 : ℝ) (718109557/655360000 : ℝ) (3969467931/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov500 hρ hρr (by linarith) hc

theorem cov498 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44880871/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436203493/1310720000 : ℝ) with hb | hb
  · exact ival (44880871/40960000 : ℝ) (1436203493/1310720000 : ℝ) (124046361/40960000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov499 hρ hρr (by linarith) hc

theorem cov497 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436172251/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44880871/40960000 : ℝ) with hb | hb
  · exact ival (1436172251/1310720000 : ℝ) (44880871/40960000 : ℝ) (3969499173/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov498 hρ hρr (by linarith) hc

theorem cov496 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143615663/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436172251/1310720000 : ℝ) with hb | hb
  · exact ival (143615663/131072000 : ℝ) (1436172251/1310720000 : ℝ) (1984757397/655360000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov497 hρ hρr (by linarith) hc

theorem cov495 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436141009/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143615663/131072000 : ℝ) with hb | hb
  · exact ival (1436141009/1310720000 : ℝ) (143615663/131072000 : ℝ) (793906083/262144000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov496 hρ hρr (by linarith) hc

theorem cov494 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359031347/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436141009/1310720000 : ℝ) with hb | hb
  · exact ival (359031347/327680000 : ℝ) (1436141009/1310720000 : ℝ) (992386509/327680000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov495 hρ hρr (by linarith) hc

theorem cov493 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436109767/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359031347/327680000 : ℝ) with hb | hb
  · exact ival (1436109767/1310720000 : ℝ) (359031347/327680000 : ℝ) (3969561657/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov494 hρ hρr (by linarith) hc

theorem cov492 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718047073/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436109767/1310720000 : ℝ) with hb | hb
  · exact ival (718047073/655360000 : ℝ) (1436109767/1310720000 : ℝ) (1984788639/655360000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov493 hρ hρr (by linarith) hc

theorem cov491 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57443141/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718047073/655360000 : ℝ) with hb | hb
  · exact ival (57443141/52428800 : ℝ) (718047073/655360000 : ℝ) (3969592899/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov492 hρ hρr (by linarith) hc

theorem cov490 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179507863/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57443141/52428800 : ℝ) with hb | hb
  · exact ival (179507863/163840000 : ℝ) (57443141/52428800 : ℝ) (99240213/32768000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov491 hρ hρr (by linarith) hc

theorem cov489 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436047283/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179507863/163840000 : ℝ) with hb | hb
  · exact ival (1436047283/1310720000 : ℝ) (179507863/163840000 : ℝ) (3969624141/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov490 hρ hρr (by linarith) hc

theorem cov488 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (718015831/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436047283/1310720000 : ℝ) with hb | hb
  · exact ival (718015831/655360000 : ℝ) (1436047283/1310720000 : ℝ) (1984819881/655360000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov489 hρ hρr (by linarith) hc

theorem cov487 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1436016041/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (718015831/655360000 : ℝ) with hb | hb
  · exact ival (1436016041/1310720000 : ℝ) (718015831/655360000 : ℝ) (3969655383/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov488 hρ hρr (by linarith) hc

theorem cov486 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71800021/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1436016041/1310720000 : ℝ) with hb | hb
  · exact ival (71800021/65536000 : ℝ) (1436016041/1310720000 : ℝ) (992417751/327680000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov487 hρ hρr (by linarith) hc

theorem cov485 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1435984799/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71800021/65536000 : ℝ) with hb | hb
  · exact ival (1435984799/1310720000 : ℝ) (71800021/65536000 : ℝ) (31757493/10485760 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov486 hρ hρr (by linarith) hc

theorem cov484 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717984589/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1435984799/1310720000 : ℝ) with hb | hb
  · exact ival (717984589/655360000 : ℝ) (1435984799/1310720000 : ℝ) (1984851123/655360000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov485 hρ hρr (by linarith) hc

theorem cov483 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1435953557/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717984589/655360000 : ℝ) with hb | hb
  · exact ival (1435953557/1310720000 : ℝ) (717984589/655360000 : ℝ) (3969717867/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov484 hρ hρr (by linarith) hc

theorem cov482 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89746121/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1435953557/1310720000 : ℝ) with hb | hb
  · exact ival (89746121/81920000 : ℝ) (1435953557/1310720000 : ℝ) (248108343/81920000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov483 hρ hρr (by linarith) hc

theorem cov481 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (287184463/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89746121/81920000 : ℝ) with hb | hb
  · exact ival (287184463/262144000 : ℝ) (89746121/81920000 : ℝ) (3969749109/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov482 hρ hρr (by linarith) hc

theorem cov480 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717953347/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (287184463/262144000 : ℝ) with hb | hb
  · exact ival (717953347/655360000 : ℝ) (287184463/262144000 : ℝ) (396976473/131072000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov481 hρ hρr (by linarith) hc

theorem cov479 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1435891073/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717953347/655360000 : ℝ) with hb | hb
  · exact ival (1435891073/1310720000 : ℝ) (717953347/655360000 : ℝ) (3969780351/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov480 hρ hρr (by linarith) hc

theorem cov478 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358968863/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1435891073/1310720000 : ℝ) with hb | hb
  · exact ival (358968863/327680000 : ℝ) (1435891073/1310720000 : ℝ) (992448993/327680000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov479 hρ hρr (by linarith) hc

theorem cov477 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1435859831/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358968863/327680000 : ℝ) with hb | hb
  · exact ival (1435859831/1310720000 : ℝ) (358968863/327680000 : ℝ) (3969811593/1310720000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov478 hρ hρr (by linarith) hc

theorem cov476 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143584421/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1435859831/1310720000 : ℝ) with hb | hb
  · exact ival (143584421/131072000 : ℝ) (1435859831/1310720000 : ℝ) (1984913607/655360000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov477 hρ hρr (by linarith) hc

theorem cov475 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1435828589/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143584421/131072000 : ℝ) with hb | hb
  · exact ival (1435828589/1310720000 : ℝ) (143584421/131072000 : ℝ) (793968567/262144000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov476 hρ hρr (by linarith) hc

theorem cov474 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179476621/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1435828589/1310720000 : ℝ) with hb | hb
  · exact ival (179476621/163840000 : ℝ) (1435828589/1310720000 : ℝ) (496232307/163840000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov475 hρ hρr (by linarith) hc

theorem cov473 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717890863/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179476621/163840000 : ℝ) with hb | hb
  · exact ival (717890863/655360000 : ℝ) (179476621/163840000 : ℝ) (1984944849/655360000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov474 hρ hρr (by linarith) hc

theorem cov472 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358937621/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717890863/655360000 : ℝ) with hb | hb
  · exact ival (358937621/327680000 : ℝ) (717890863/655360000 : ℝ) (198496047/65536000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov473 hρ hρr (by linarith) hc

theorem cov471 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717859621/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358937621/327680000 : ℝ) with hb | hb
  · exact ival (717859621/655360000 : ℝ) (358937621/327680000 : ℝ) (1984976091/655360000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov472 hρ hρr (by linarith) hc

theorem cov470 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179461/163840 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717859621/655360000 : ℝ) with hb | hb
  · exact ival (179461/163840 : ℝ) (717859621/655360000 : ℝ) (62030991/20480000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov471 hρ hρr (by linarith) hc

theorem cov469 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717828379/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179461/163840 : ℝ) with hb | hb
  · exact ival (717828379/655360000 : ℝ) (179461/163840 : ℝ) (1985007333/655360000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov470 hρ hρr (by linarith) hc

theorem cov468 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358906379/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717828379/655360000 : ℝ) with hb | hb
  · exact ival (358906379/327680000 : ℝ) (717828379/655360000 : ℝ) (992511477/327680000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov469 hρ hρr (by linarith) hc

theorem cov467 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717797137/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358906379/327680000 : ℝ) with hb | hb
  · exact ival (717797137/655360000 : ℝ) (358906379/327680000 : ℝ) (79401543/26214400 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov468 hρ hρr (by linarith) hc

theorem cov466 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179445379/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717797137/655360000 : ℝ) with hb | hb
  · exact ival (179445379/163840000 : ℝ) (717797137/655360000 : ℝ) (496263549/163840000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov467 hρ hρr (by linarith) hc

theorem cov465 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143553179/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179445379/163840000 : ℝ) with hb | hb
  · exact ival (143553179/131072000 : ℝ) (179445379/163840000 : ℝ) (1985069817/655360000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov466 hρ hρr (by linarith) hc

theorem cov464 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358875137/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143553179/131072000 : ℝ) with hb | hb
  · exact ival (358875137/327680000 : ℝ) (143553179/131072000 : ℝ) (992542719/327680000 : ℝ) (561/512 : ℝ) (1551/512 : ℝ) (456981403/5000000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg42.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov465 hρ hρr (by linarith) hc

theorem cov463 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717734653/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358875137/327680000 : ℝ) with hb | hb
  · exact ival (717734653/655360000 : ℝ) (358875137/327680000 : ℝ) (1985101059/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov464 hρ hρr (by linarith) hc

theorem cov462 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89714879/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717734653/655360000 : ℝ) with hb | hb
  · exact ival (89714879/81920000 : ℝ) (717734653/655360000 : ℝ) (49627917/16384000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov463 hρ hρr (by linarith) hc

theorem cov461 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717703411/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89714879/81920000 : ℝ) with hb | hb
  · exact ival (717703411/655360000 : ℝ) (89714879/81920000 : ℝ) (1985132301/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov462 hρ hρr (by linarith) hc

theorem cov460 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71768779/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717703411/655360000 : ℝ) with hb | hb
  · exact ival (71768779/65536000 : ℝ) (717703411/655360000 : ℝ) (992573961/327680000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov461 hρ hρr (by linarith) hc

theorem cov459 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717672169/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71768779/65536000 : ℝ) with hb | hb
  · exact ival (717672169/655360000 : ℝ) (71768779/65536000 : ℝ) (1985163543/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov460 hρ hρr (by linarith) hc

theorem cov458 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179414137/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717672169/655360000 : ℝ) with hb | hb
  · exact ival (179414137/163840000 : ℝ) (717672169/655360000 : ℝ) (496294791/163840000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov459 hρ hρr (by linarith) hc

theorem cov457 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717640927/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179414137/163840000 : ℝ) with hb | hb
  · exact ival (717640927/655360000 : ℝ) (179414137/163840000 : ℝ) (397038957/131072000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov458 hρ hρr (by linarith) hc

theorem cov456 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358812653/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717640927/655360000 : ℝ) with hb | hb
  · exact ival (358812653/327680000 : ℝ) (717640927/655360000 : ℝ) (992605203/327680000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov457 hρ hρr (by linarith) hc

theorem cov455 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143521937/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358812653/327680000 : ℝ) with hb | hb
  · exact ival (143521937/131072000 : ℝ) (358812653/327680000 : ℝ) (1985226027/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov456 hρ hρr (by linarith) hc

theorem cov454 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44849629/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143521937/131072000 : ℝ) with hb | hb
  · exact ival (44849629/40960000 : ℝ) (143521937/131072000 : ℝ) (124077603/40960000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov455 hρ hρr (by linarith) hc

theorem cov453 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717578443/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44849629/40960000 : ℝ) with hb | hb
  · exact ival (717578443/655360000 : ℝ) (44849629/40960000 : ℝ) (1985257269/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov454 hρ hρr (by linarith) hc

theorem cov452 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358781411/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717578443/655360000 : ℝ) with hb | hb
  · exact ival (358781411/327680000 : ℝ) (717578443/655360000 : ℝ) (198527289/65536000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov453 hρ hρr (by linarith) hc

theorem cov451 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717547201/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358781411/327680000 : ℝ) with hb | hb
  · exact ival (717547201/655360000 : ℝ) (358781411/327680000 : ℝ) (1985288511/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov452 hρ hρr (by linarith) hc

theorem cov450 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35876579/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717547201/655360000 : ℝ) with hb | hb
  · exact ival (35876579/32768000 : ℝ) (717547201/655360000 : ℝ) (496326033/163840000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov451 hρ hρr (by linarith) hc

theorem cov449 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717515959/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35876579/32768000 : ℝ) with hb | hb
  · exact ival (717515959/655360000 : ℝ) (35876579/32768000 : ℝ) (1985319753/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov450 hρ hρr (by linarith) hc

theorem cov448 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358750169/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717515959/655360000 : ℝ) with hb | hb
  · exact ival (358750169/327680000 : ℝ) (717515959/655360000 : ℝ) (992667687/327680000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov449 hρ hρr (by linarith) hc

theorem cov447 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717484717/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358750169/327680000 : ℝ) with hb | hb
  · exact ival (717484717/655360000 : ℝ) (358750169/327680000 : ℝ) (397070199/131072000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov448 hρ hρr (by linarith) hc

theorem cov446 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89683637/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717484717/655360000 : ℝ) with hb | hb
  · exact ival (89683637/81920000 : ℝ) (717484717/655360000 : ℝ) (248170827/81920000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov447 hρ hρr (by linarith) hc

theorem cov445 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28698139/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89683637/81920000 : ℝ) with hb | hb
  · exact ival (28698139/26214400 : ℝ) (89683637/81920000 : ℝ) (1985382237/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov446 hρ hρr (by linarith) hc

theorem cov444 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358718927/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28698139/26214400 : ℝ) with hb | hb
  · exact ival (358718927/327680000 : ℝ) (28698139/26214400 : ℝ) (992698929/327680000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov445 hρ hρr (by linarith) hc

theorem cov443 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717422233/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358718927/327680000 : ℝ) with hb | hb
  · exact ival (717422233/655360000 : ℝ) (358718927/327680000 : ℝ) (1985413479/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov444 hρ hρr (by linarith) hc

theorem cov442 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179351653/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717422233/655360000 : ℝ) with hb | hb
  · exact ival (179351653/163840000 : ℝ) (717422233/655360000 : ℝ) (19854291/6553600 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov443 hρ hρr (by linarith) hc

theorem cov441 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717390991/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179351653/163840000 : ℝ) with hb | hb
  · exact ival (717390991/655360000 : ℝ) (179351653/163840000 : ℝ) (1985444721/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov442 hρ hρr (by linarith) hc

theorem cov440 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71737537/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717390991/655360000 : ℝ) with hb | hb
  · exact ival (71737537/65536000 : ℝ) (717390991/655360000 : ℝ) (992730171/327680000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov441 hρ hρr (by linarith) hc

theorem cov439 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717359749/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71737537/65536000 : ℝ) with hb | hb
  · exact ival (717359749/655360000 : ℝ) (71737537/65536000 : ℝ) (1985475963/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov440 hρ hρr (by linarith) hc

theorem cov438 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5604251/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717359749/655360000 : ℝ) with hb | hb
  · exact ival (5604251/5120000 : ℝ) (717359749/655360000 : ℝ) (15511653/5120000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov439 hρ hρr (by linarith) hc

theorem cov437 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717328507/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5604251/5120000 : ℝ) with hb | hb
  · exact ival (717328507/655360000 : ℝ) (5604251/5120000 : ℝ) (397101441/131072000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov438 hρ hρr (by linarith) hc

theorem cov436 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358656443/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717328507/655360000 : ℝ) with hb | hb
  · exact ival (358656443/327680000 : ℝ) (717328507/655360000 : ℝ) (992761413/327680000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov437 hρ hρr (by linarith) hc

theorem cov435 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143459453/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358656443/327680000 : ℝ) with hb | hb
  · exact ival (143459453/131072000 : ℝ) (358656443/327680000 : ℝ) (1985538447/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov436 hρ hρr (by linarith) hc

theorem cov434 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179320411/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143459453/131072000 : ℝ) with hb | hb
  · exact ival (179320411/163840000 : ℝ) (143459453/131072000 : ℝ) (496388517/163840000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov435 hρ hρr (by linarith) hc

theorem cov433 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717266023/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179320411/163840000 : ℝ) with hb | hb
  · exact ival (717266023/655360000 : ℝ) (179320411/163840000 : ℝ) (1985569689/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov434 hρ hρr (by linarith) hc

theorem cov432 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358625201/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717266023/655360000 : ℝ) with hb | hb
  · exact ival (358625201/327680000 : ℝ) (717266023/655360000 : ℝ) (198558531/65536000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov433 hρ hρr (by linarith) hc

theorem cov431 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717234781/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358625201/327680000 : ℝ) with hb | hb
  · exact ival (717234781/655360000 : ℝ) (358625201/327680000 : ℝ) (1985600931/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov432 hρ hρr (by linarith) hc

theorem cov430 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17930479/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717234781/655360000 : ℝ) with hb | hb
  · exact ival (17930479/16384000 : ℝ) (717234781/655360000 : ℝ) (248202069/81920000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov431 hρ hρr (by linarith) hc

theorem cov429 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717203539/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17930479/16384000 : ℝ) with hb | hb
  · exact ival (717203539/655360000 : ℝ) (17930479/16384000 : ℝ) (1985632173/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov430 hρ hρr (by linarith) hc

theorem cov428 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358593959/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717203539/655360000 : ℝ) with hb | hb
  · exact ival (358593959/327680000 : ℝ) (717203539/655360000 : ℝ) (992823897/327680000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov429 hρ hρr (by linarith) hc

theorem cov427 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717172297/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358593959/327680000 : ℝ) with hb | hb
  · exact ival (717172297/655360000 : ℝ) (358593959/327680000 : ℝ) (397132683/131072000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov428 hρ hρr (by linarith) hc

theorem cov426 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179289169/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717172297/655360000 : ℝ) with hb | hb
  · exact ival (179289169/163840000 : ℝ) (717172297/655360000 : ℝ) (496419759/163840000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov427 hρ hρr (by linarith) hc

theorem cov425 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143428211/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179289169/163840000 : ℝ) with hb | hb
  · exact ival (143428211/131072000 : ℝ) (179289169/163840000 : ℝ) (1985694657/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov426 hρ hρr (by linarith) hc

theorem cov424 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358562717/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143428211/131072000 : ℝ) with hb | hb
  · exact ival (358562717/327680000 : ℝ) (143428211/131072000 : ℝ) (992855139/327680000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov425 hρ hρr (by linarith) hc

theorem cov423 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717109813/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358562717/327680000 : ℝ) with hb | hb
  · exact ival (717109813/655360000 : ℝ) (358562717/327680000 : ℝ) (1985725899/655360000 : ℝ) (1121/1024 : ℝ) (1551/512 : ℝ) (36201847/400000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg41.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov424 hρ hρr (by linarith) hc

theorem cov422 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44818387/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717109813/655360000 : ℝ) with hb | hb
  · exact ival (44818387/40960000 : ℝ) (717109813/655360000 : ℝ) (24821769/8192000 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov423 hρ hρr (by linarith) hc

theorem cov421 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717078571/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44818387/40960000 : ℝ) with hb | hb
  · exact ival (717078571/655360000 : ℝ) (44818387/40960000 : ℝ) (1985757141/655360000 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov422 hρ hρr (by linarith) hc

theorem cov420 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14341259/13107200 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717078571/655360000 : ℝ) with hb | hb
  · exact ival (14341259/13107200 : ℝ) (717078571/655360000 : ℝ) (992886381/327680000 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov421 hρ hρr (by linarith) hc

theorem cov419 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717047329/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14341259/13107200 : ℝ) with hb | hb
  · exact ival (717047329/655360000 : ℝ) (14341259/13107200 : ℝ) (1985788383/655360000 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov420 hρ hρr (by linarith) hc

theorem cov418 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179257927/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717047329/655360000 : ℝ) with hb | hb
  · exact ival (179257927/163840000 : ℝ) (717047329/655360000 : ℝ) (496451001/163840000 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov419 hρ hρr (by linarith) hc

theorem cov417 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (717016087/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179257927/163840000 : ℝ) with hb | hb
  · exact ival (717016087/655360000 : ℝ) (179257927/163840000 : ℝ) (15886557/5242880 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov418 hρ hρr (by linarith) hc

theorem cov416 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358500233/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (717016087/655360000 : ℝ) with hb | hb
  · exact ival (358500233/327680000 : ℝ) (717016087/655360000 : ℝ) (992917623/327680000 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov417 hρ hρr (by linarith) hc

theorem cov415 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143396969/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358500233/327680000 : ℝ) with hb | hb
  · exact ival (143396969/131072000 : ℝ) (358500233/327680000 : ℝ) (1985850867/655360000 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov416 hρ hρr (by linarith) hc

theorem cov414 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89621153/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143396969/131072000 : ℝ) with hb | hb
  · exact ival (89621153/81920000 : ℝ) (143396969/131072000 : ℝ) (248233311/81920000 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov415 hρ hρr (by linarith) hc

theorem cov413 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716953603/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89621153/81920000 : ℝ) with hb | hb
  · exact ival (716953603/655360000 : ℝ) (89621153/81920000 : ℝ) (1985882109/655360000 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov414 hρ hρr (by linarith) hc

theorem cov412 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358468991/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716953603/655360000 : ℝ) with hb | hb
  · exact ival (358468991/327680000 : ℝ) (716953603/655360000 : ℝ) (198589773/65536000 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov413 hρ hρr (by linarith) hc

theorem cov411 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716922361/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358468991/327680000 : ℝ) with hb | hb
  · exact ival (716922361/655360000 : ℝ) (358468991/327680000 : ℝ) (1985913351/655360000 : ℝ) (35/32 : ℝ) (1551/512 : ℝ) (224030397/2500000000 : ℝ) (11083305377/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg49.1 (by norm_num) (by norm_num)
  · exact cov412 hρ hρr (by linarith) hc

theorem cov410 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35845337/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716922361/655360000 : ℝ) with hb | hb
  · exact ival (35845337/32768000 : ℝ) (716922361/655360000 : ℝ) (496482243/163840000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov411 hρ hρr (by linarith) hc

theorem cov409 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716891119/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35845337/32768000 : ℝ) with hb | hb
  · exact ival (716891119/655360000 : ℝ) (35845337/32768000 : ℝ) (1985944593/655360000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov410 hρ hρr (by linarith) hc

theorem cov408 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358437749/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716891119/655360000 : ℝ) with hb | hb
  · exact ival (358437749/327680000 : ℝ) (716891119/655360000 : ℝ) (992980107/327680000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov409 hρ hρr (by linarith) hc

theorem cov407 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716859877/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358437749/327680000 : ℝ) with hb | hb
  · exact ival (716859877/655360000 : ℝ) (358437749/327680000 : ℝ) (397195167/131072000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov408 hρ hρr (by linarith) hc

theorem cov406 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22401383/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716859877/655360000 : ℝ) with hb | hb
  · exact ival (22401383/20480000 : ℝ) (716859877/655360000 : ℝ) (62062233/20480000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov407 hρ hρr (by linarith) hc

theorem cov405 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143365727/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22401383/20480000 : ℝ) with hb | hb
  · exact ival (143365727/131072000 : ℝ) (22401383/20480000 : ℝ) (1986007077/655360000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov406 hρ hρr (by linarith) hc

theorem cov404 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358406507/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143365727/131072000 : ℝ) with hb | hb
  · exact ival (358406507/327680000 : ℝ) (143365727/131072000 : ℝ) (993011349/327680000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov405 hρ hρr (by linarith) hc

theorem cov403 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716797393/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358406507/327680000 : ℝ) with hb | hb
  · exact ival (716797393/655360000 : ℝ) (358406507/327680000 : ℝ) (1986038319/655360000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov404 hρ hρr (by linarith) hc

theorem cov402 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179195443/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716797393/655360000 : ℝ) with hb | hb
  · exact ival (179195443/163840000 : ℝ) (716797393/655360000 : ℝ) (99302697/32768000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov403 hρ hρr (by linarith) hc

theorem cov401 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716766151/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179195443/163840000 : ℝ) with hb | hb
  · exact ival (716766151/655360000 : ℝ) (179195443/163840000 : ℝ) (1986069561/655360000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov402 hρ hρr (by linarith) hc

theorem cov400 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71675053/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716766151/655360000 : ℝ) with hb | hb
  · exact ival (71675053/65536000 : ℝ) (716766151/655360000 : ℝ) (993042591/327680000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov401 hρ hρr (by linarith) hc

theorem cov399 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716734909/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71675053/65536000 : ℝ) with hb | hb
  · exact ival (716734909/655360000 : ℝ) (71675053/65536000 : ℝ) (1986100803/655360000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov400 hρ hρr (by linarith) hc

theorem cov398 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89589911/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716734909/655360000 : ℝ) with hb | hb
  · exact ival (89589911/81920000 : ℝ) (716734909/655360000 : ℝ) (248264553/81920000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov399 hρ hρr (by linarith) hc

theorem cov397 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716703667/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89589911/81920000 : ℝ) with hb | hb
  · exact ival (716703667/655360000 : ℝ) (89589911/81920000 : ℝ) (397226409/131072000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov398 hρ hρr (by linarith) hc

theorem cov396 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358344023/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716703667/655360000 : ℝ) with hb | hb
  · exact ival (358344023/327680000 : ℝ) (716703667/655360000 : ℝ) (993073833/327680000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov397 hρ hρr (by linarith) hc

theorem cov395 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28666897/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358344023/327680000 : ℝ) with hb | hb
  · exact ival (28666897/26214400 : ℝ) (358344023/327680000 : ℝ) (1986163287/655360000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov396 hρ hρr (by linarith) hc

theorem cov394 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179164201/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28666897/26214400 : ℝ) with hb | hb
  · exact ival (179164201/163840000 : ℝ) (28666897/26214400 : ℝ) (496544727/163840000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov395 hρ hρr (by linarith) hc

theorem cov393 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716641183/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179164201/163840000 : ℝ) with hb | hb
  · exact ival (716641183/655360000 : ℝ) (179164201/163840000 : ℝ) (1986194529/655360000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov394 hρ hρr (by linarith) hc

theorem cov392 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358312781/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716641183/655360000 : ℝ) with hb | hb
  · exact ival (358312781/327680000 : ℝ) (716641183/655360000 : ℝ) (39724203/13107200 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov393 hρ hρr (by linarith) hc

theorem cov391 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716609941/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358312781/327680000 : ℝ) with hb | hb
  · exact ival (716609941/655360000 : ℝ) (358312781/327680000 : ℝ) (1986225771/655360000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov392 hρ hρr (by linarith) hc

theorem cov390 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8957429/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716609941/655360000 : ℝ) with hb | hb
  · exact ival (8957429/8192000 : ℝ) (716609941/655360000 : ℝ) (124140087/40960000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov391 hρ hρr (by linarith) hc

theorem cov389 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716578699/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8957429/8192000 : ℝ) with hb | hb
  · exact ival (716578699/655360000 : ℝ) (8957429/8192000 : ℝ) (1986257013/655360000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov390 hρ hρr (by linarith) hc

theorem cov388 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358281539/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716578699/655360000 : ℝ) with hb | hb
  · exact ival (358281539/327680000 : ℝ) (716578699/655360000 : ℝ) (993136317/327680000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov389 hρ hρr (by linarith) hc

theorem cov387 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716547457/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358281539/327680000 : ℝ) with hb | hb
  · exact ival (716547457/655360000 : ℝ) (358281539/327680000 : ℝ) (397257651/131072000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov388 hρ hρr (by linarith) hc

theorem cov386 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179132959/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716547457/655360000 : ℝ) with hb | hb
  · exact ival (179132959/163840000 : ℝ) (716547457/655360000 : ℝ) (496575969/163840000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov387 hρ hρr (by linarith) hc

theorem cov385 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143303243/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179132959/163840000 : ℝ) with hb | hb
  · exact ival (143303243/131072000 : ℝ) (179132959/163840000 : ℝ) (1986319497/655360000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov386 hρ hρr (by linarith) hc

theorem cov384 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358250297/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143303243/131072000 : ℝ) with hb | hb
  · exact ival (358250297/327680000 : ℝ) (143303243/131072000 : ℝ) (993167559/327680000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov385 hρ hρr (by linarith) hc

theorem cov383 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716484973/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358250297/327680000 : ℝ) with hb | hb
  · exact ival (716484973/655360000 : ℝ) (358250297/327680000 : ℝ) (1986350739/655360000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov384 hρ hρr (by linarith) hc

theorem cov382 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89558669/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716484973/655360000 : ℝ) with hb | hb
  · exact ival (89558669/81920000 : ℝ) (716484973/655360000 : ℝ) (49659159/16384000 : ℝ) (35/32 : ℝ) (97/32 : ℝ) (224030397/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov383 hρ hρr (by linarith) hc

theorem cov381 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716453731/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89558669/81920000 : ℝ) with hb | hb
  · exact ival (716453731/655360000 : ℝ) (89558669/81920000 : ℝ) (1986381981/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov382 hρ hρr (by linarith) hc

theorem cov380 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71643811/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716453731/655360000 : ℝ) with hb | hb
  · exact ival (71643811/65536000 : ℝ) (716453731/655360000 : ℝ) (993198801/327680000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov381 hρ hρr (by linarith) hc

theorem cov379 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716422489/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71643811/65536000 : ℝ) with hb | hb
  · exact ival (716422489/655360000 : ℝ) (71643811/65536000 : ℝ) (1986413223/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov380 hρ hρr (by linarith) hc

theorem cov378 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179101717/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716422489/655360000 : ℝ) with hb | hb
  · exact ival (179101717/163840000 : ℝ) (716422489/655360000 : ℝ) (496607211/163840000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov379 hρ hρr (by linarith) hc

theorem cov377 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716391247/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179101717/163840000 : ℝ) with hb | hb
  · exact ival (716391247/655360000 : ℝ) (179101717/163840000 : ℝ) (397288893/131072000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov378 hρ hρr (by linarith) hc

theorem cov376 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358187813/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716391247/655360000 : ℝ) with hb | hb
  · exact ival (358187813/327680000 : ℝ) (716391247/655360000 : ℝ) (993230043/327680000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov377 hρ hρr (by linarith) hc

theorem cov375 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143272001/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358187813/327680000 : ℝ) with hb | hb
  · exact ival (143272001/131072000 : ℝ) (358187813/327680000 : ℝ) (1986475707/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov376 hρ hρr (by linarith) hc

theorem cov374 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11192881/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143272001/131072000 : ℝ) with hb | hb
  · exact ival (11192881/10240000 : ℝ) (143272001/131072000 : ℝ) (31038927/10240000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov375 hρ hρr (by linarith) hc

theorem cov373 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716328763/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11192881/10240000 : ℝ) with hb | hb
  · exact ival (716328763/655360000 : ℝ) (11192881/10240000 : ℝ) (1986506949/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov374 hρ hρr (by linarith) hc

theorem cov372 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358156571/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716328763/655360000 : ℝ) with hb | hb
  · exact ival (358156571/327680000 : ℝ) (716328763/655360000 : ℝ) (198652257/65536000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov373 hρ hρr (by linarith) hc

theorem cov371 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716297521/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358156571/327680000 : ℝ) with hb | hb
  · exact ival (716297521/655360000 : ℝ) (358156571/327680000 : ℝ) (1986538191/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov372 hρ hρr (by linarith) hc

theorem cov370 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7162819/6553600 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716297521/655360000 : ℝ) with hb | hb
  · exact ival (7162819/6553600 : ℝ) (716297521/655360000 : ℝ) (496638453/163840000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov371 hρ hρr (by linarith) hc

theorem cov369 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716266279/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7162819/6553600 : ℝ) with hb | hb
  · exact ival (716266279/655360000 : ℝ) (7162819/6553600 : ℝ) (1986569433/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov370 hρ hρr (by linarith) hc

theorem cov368 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358125329/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716266279/655360000 : ℝ) with hb | hb
  · exact ival (358125329/327680000 : ℝ) (716266279/655360000 : ℝ) (993292527/327680000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov369 hρ hρr (by linarith) hc

theorem cov367 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716235037/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358125329/327680000 : ℝ) with hb | hb
  · exact ival (716235037/655360000 : ℝ) (358125329/327680000 : ℝ) (79464027/26214400 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov368 hρ hρr (by linarith) hc

theorem cov366 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89527427/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716235037/655360000 : ℝ) with hb | hb
  · exact ival (89527427/81920000 : ℝ) (716235037/655360000 : ℝ) (248327037/81920000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov367 hρ hρr (by linarith) hc

theorem cov365 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143240759/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89527427/81920000 : ℝ) with hb | hb
  · exact ival (143240759/131072000 : ℝ) (89527427/81920000 : ℝ) (1986631917/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov366 hρ hρr (by linarith) hc

theorem cov364 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358094087/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143240759/131072000 : ℝ) with hb | hb
  · exact ival (358094087/327680000 : ℝ) (143240759/131072000 : ℝ) (993323769/327680000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov365 hρ hρr (by linarith) hc

theorem cov363 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716172553/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358094087/327680000 : ℝ) with hb | hb
  · exact ival (716172553/655360000 : ℝ) (358094087/327680000 : ℝ) (1986663159/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov364 hρ hρr (by linarith) hc

theorem cov362 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179039233/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716172553/655360000 : ℝ) with hb | hb
  · exact ival (179039233/163840000 : ℝ) (716172553/655360000 : ℝ) (99333939/32768000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov363 hρ hρr (by linarith) hc

theorem cov361 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716141311/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179039233/163840000 : ℝ) with hb | hb
  · exact ival (716141311/655360000 : ℝ) (179039233/163840000 : ℝ) (1986694401/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov362 hρ hρr (by linarith) hc

theorem cov360 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71612569/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716141311/655360000 : ℝ) with hb | hb
  · exact ival (71612569/65536000 : ℝ) (716141311/655360000 : ℝ) (993355011/327680000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov361 hρ hρr (by linarith) hc

theorem cov359 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716110069/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71612569/65536000 : ℝ) with hb | hb
  · exact ival (716110069/655360000 : ℝ) (71612569/65536000 : ℝ) (1986725643/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov360 hρ hρr (by linarith) hc

theorem cov358 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44755903/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716110069/655360000 : ℝ) with hb | hb
  · exact ival (44755903/40960000 : ℝ) (716110069/655360000 : ℝ) (124171329/40960000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov359 hρ hρr (by linarith) hc

theorem cov357 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716078827/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44755903/40960000 : ℝ) with hb | hb
  · exact ival (716078827/655360000 : ℝ) (44755903/40960000 : ℝ) (397351377/131072000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov358 hρ hρr (by linarith) hc

theorem cov356 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358031603/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716078827/655360000 : ℝ) with hb | hb
  · exact ival (358031603/327680000 : ℝ) (716078827/655360000 : ℝ) (993386253/327680000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov357 hρ hρr (by linarith) hc

theorem cov355 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143209517/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358031603/327680000 : ℝ) with hb | hb
  · exact ival (143209517/131072000 : ℝ) (358031603/327680000 : ℝ) (1986788127/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov356 hρ hρr (by linarith) hc

theorem cov354 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (179007991/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143209517/131072000 : ℝ) with hb | hb
  · exact ival (179007991/163840000 : ℝ) (143209517/131072000 : ℝ) (496700937/163840000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov355 hρ hρr (by linarith) hc

theorem cov353 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (716016343/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (179007991/163840000 : ℝ) with hb | hb
  · exact ival (716016343/655360000 : ℝ) (179007991/163840000 : ℝ) (1986819369/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov354 hρ hρr (by linarith) hc

theorem cov352 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (358000361/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (716016343/655360000 : ℝ) with hb | hb
  · exact ival (358000361/327680000 : ℝ) (716016343/655360000 : ℝ) (198683499/65536000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov353 hρ hρr (by linarith) hc

theorem cov351 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715985101/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (358000361/327680000 : ℝ) with hb | hb
  · exact ival (715985101/655360000 : ℝ) (358000361/327680000 : ℝ) (1986850611/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov352 hρ hρr (by linarith) hc

theorem cov350 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17899237/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715985101/655360000 : ℝ) with hb | hb
  · exact ival (17899237/16384000 : ℝ) (715985101/655360000 : ℝ) (248358279/81920000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov351 hρ hρr (by linarith) hc

theorem cov349 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715953859/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17899237/16384000 : ℝ) with hb | hb
  · exact ival (715953859/655360000 : ℝ) (17899237/16384000 : ℝ) (1986881853/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov350 hρ hρr (by linarith) hc

theorem cov348 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357969119/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715953859/655360000 : ℝ) with hb | hb
  · exact ival (357969119/327680000 : ℝ) (715953859/655360000 : ℝ) (993448737/327680000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov349 hρ hρr (by linarith) hc

theorem cov347 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715922617/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357969119/327680000 : ℝ) with hb | hb
  · exact ival (715922617/655360000 : ℝ) (357969119/327680000 : ℝ) (397382619/131072000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov348 hρ hρr (by linarith) hc

theorem cov346 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178976749/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715922617/655360000 : ℝ) with hb | hb
  · exact ival (178976749/163840000 : ℝ) (715922617/655360000 : ℝ) (496732179/163840000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov347 hρ hρr (by linarith) hc

theorem cov345 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5727131/5242880 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178976749/163840000 : ℝ) with hb | hb
  · exact ival (5727131/5242880 : ℝ) (178976749/163840000 : ℝ) (1986944337/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov346 hρ hρr (by linarith) hc

theorem cov344 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357937877/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5727131/5242880 : ℝ) with hb | hb
  · exact ival (357937877/327680000 : ℝ) (5727131/5242880 : ℝ) (993479979/327680000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov345 hρ hρr (by linarith) hc

theorem cov343 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715860133/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357937877/327680000 : ℝ) with hb | hb
  · exact ival (715860133/655360000 : ℝ) (357937877/327680000 : ℝ) (1986975579/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov344 hρ hρr (by linarith) hc

theorem cov342 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22370141/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715860133/655360000 : ℝ) with hb | hb
  · exact ival (22370141/20480000 : ℝ) (715860133/655360000 : ℝ) (2483739/819200 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov343 hρ hρr (by linarith) hc

theorem cov341 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715828891/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22370141/20480000 : ℝ) with hb | hb
  · exact ival (715828891/655360000 : ℝ) (22370141/20480000 : ℝ) (1987006821/655360000 : ℝ) (1119/1024 : ℝ) (97/32 : ℝ) (221797257/2500000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg39.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov342 hρ hρr (by linarith) hc

theorem cov340 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71581327/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715828891/655360000 : ℝ) with hb | hb
  · exact ival (71581327/65536000 : ℝ) (715828891/655360000 : ℝ) (993511221/327680000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov341 hρ hρr (by linarith) hc

theorem cov339 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715797649/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71581327/65536000 : ℝ) with hb | hb
  · exact ival (715797649/655360000 : ℝ) (71581327/65536000 : ℝ) (1987038063/655360000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov340 hρ hρr (by linarith) hc

theorem cov338 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178945507/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715797649/655360000 : ℝ) with hb | hb
  · exact ival (178945507/163840000 : ℝ) (715797649/655360000 : ℝ) (496763421/163840000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov339 hρ hρr (by linarith) hc

theorem cov337 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715766407/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178945507/163840000 : ℝ) with hb | hb
  · exact ival (715766407/655360000 : ℝ) (178945507/163840000 : ℝ) (397413861/131072000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov338 hρ hρr (by linarith) hc

theorem cov336 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357875393/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715766407/655360000 : ℝ) with hb | hb
  · exact ival (357875393/327680000 : ℝ) (715766407/655360000 : ℝ) (993542463/327680000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov337 hρ hρr (by linarith) hc

theorem cov335 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143147033/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357875393/327680000 : ℝ) with hb | hb
  · exact ival (143147033/131072000 : ℝ) (357875393/327680000 : ℝ) (1987100547/655360000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov336 hρ hρr (by linarith) hc

theorem cov334 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89464943/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143147033/131072000 : ℝ) with hb | hb
  · exact ival (89464943/81920000 : ℝ) (143147033/131072000 : ℝ) (248389521/81920000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov335 hρ hρr (by linarith) hc

theorem cov333 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715703923/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89464943/81920000 : ℝ) with hb | hb
  · exact ival (715703923/655360000 : ℝ) (89464943/81920000 : ℝ) (1987131789/655360000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov334 hρ hρr (by linarith) hc

theorem cov332 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357844151/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715703923/655360000 : ℝ) with hb | hb
  · exact ival (357844151/327680000 : ℝ) (715703923/655360000 : ℝ) (198714741/65536000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov333 hρ hρr (by linarith) hc

theorem cov331 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715672681/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357844151/327680000 : ℝ) with hb | hb
  · exact ival (715672681/655360000 : ℝ) (357844151/327680000 : ℝ) (1987163031/655360000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov332 hρ hρr (by linarith) hc

theorem cov330 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35782853/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715672681/655360000 : ℝ) with hb | hb
  · exact ival (35782853/32768000 : ℝ) (715672681/655360000 : ℝ) (496794663/163840000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov331 hρ hρr (by linarith) hc

theorem cov329 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715641439/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35782853/32768000 : ℝ) with hb | hb
  · exact ival (715641439/655360000 : ℝ) (35782853/32768000 : ℝ) (1987194273/655360000 : ℝ) (559/512 : ℝ) (97/32 : ℝ) (439124241/5000000000 : ℝ) (346554711/312500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg50.1 (by norm_num) (by norm_num)
  · exact cov330 hρ hρr (by linarith) hc

theorem cov328 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357812909/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715641439/655360000 : ℝ) with hb | hb
  · exact ival (357812909/327680000 : ℝ) (715641439/655360000 : ℝ) (993604947/327680000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov329 hρ hρr (by linarith) hc

theorem cov327 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715610197/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357812909/327680000 : ℝ) with hb | hb
  · exact ival (715610197/655360000 : ℝ) (357812909/327680000 : ℝ) (397445103/131072000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov328 hρ hρr (by linarith) hc

theorem cov326 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44724661/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715610197/655360000 : ℝ) with hb | hb
  · exact ival (44724661/40960000 : ℝ) (715610197/655360000 : ℝ) (124202571/40960000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov327 hρ hρr (by linarith) hc

theorem cov325 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143115791/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44724661/40960000 : ℝ) with hb | hb
  · exact ival (143115791/131072000 : ℝ) (44724661/40960000 : ℝ) (1987256757/655360000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov326 hρ hρr (by linarith) hc

theorem cov324 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357781667/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143115791/131072000 : ℝ) with hb | hb
  · exact ival (357781667/327680000 : ℝ) (143115791/131072000 : ℝ) (993636189/327680000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov325 hρ hρr (by linarith) hc

theorem cov323 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715547713/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357781667/327680000 : ℝ) with hb | hb
  · exact ival (715547713/655360000 : ℝ) (357781667/327680000 : ℝ) (1987287999/655360000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov324 hρ hρr (by linarith) hc

theorem cov322 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178883023/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715547713/655360000 : ℝ) with hb | hb
  · exact ival (178883023/163840000 : ℝ) (715547713/655360000 : ℝ) (99365181/32768000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov323 hρ hρr (by linarith) hc

theorem cov321 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715516471/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178883023/163840000 : ℝ) with hb | hb
  · exact ival (715516471/655360000 : ℝ) (178883023/163840000 : ℝ) (1987319241/655360000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov322 hρ hρr (by linarith) hc

theorem cov320 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14310017/13107200 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715516471/655360000 : ℝ) with hb | hb
  · exact ival (14310017/13107200 : ℝ) (715516471/655360000 : ℝ) (993667431/327680000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov321 hρ hρr (by linarith) hc

theorem cov319 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715485229/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14310017/13107200 : ℝ) with hb | hb
  · exact ival (715485229/655360000 : ℝ) (14310017/13107200 : ℝ) (1987350483/655360000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov320 hρ hρr (by linarith) hc

theorem cov318 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89433701/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715485229/655360000 : ℝ) with hb | hb
  · exact ival (89433701/81920000 : ℝ) (715485229/655360000 : ℝ) (248420763/81920000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov319 hρ hρr (by linarith) hc

theorem cov317 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (715453987/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89433701/81920000 : ℝ) with hb | hb
  · exact ival (715453987/655360000 : ℝ) (89433701/81920000 : ℝ) (79495269/26214400 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov318 hρ hρr (by linarith) hc

theorem cov316 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357719183/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (715453987/655360000 : ℝ) with hb | hb
  · exact ival (357719183/327680000 : ℝ) (715453987/655360000 : ℝ) (993698673/327680000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov317 hρ hρr (by linarith) hc

theorem cov315 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (143084549/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357719183/327680000 : ℝ) with hb | hb
  · exact ival (143084549/131072000 : ℝ) (357719183/327680000 : ℝ) (1987412967/655360000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov316 hρ hρr (by linarith) hc

theorem cov314 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178851781/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (143084549/131072000 : ℝ) with hb | hb
  · exact ival (178851781/163840000 : ℝ) (143084549/131072000 : ℝ) (496857147/163840000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov315 hρ hρr (by linarith) hc

theorem cov313 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357687941/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178851781/163840000 : ℝ) with hb | hb
  · exact ival (357687941/327680000 : ℝ) (178851781/163840000 : ℝ) (198745983/65536000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov314 hρ hρr (by linarith) hc

theorem cov312 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (558863/512000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357687941/327680000 : ℝ) with hb | hb
  · exact ival (558863/512000 : ℝ) (357687941/327680000 : ℝ) (7763637/2560000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov313 hρ hρr (by linarith) hc

theorem cov311 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357656699/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (558863/512000 : ℝ) with hb | hb
  · exact ival (357656699/327680000 : ℝ) (558863/512000 : ℝ) (993761157/327680000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov312 hρ hρr (by linarith) hc

theorem cov310 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178820539/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357656699/327680000 : ℝ) with hb | hb
  · exact ival (178820539/163840000 : ℝ) (357656699/327680000 : ℝ) (496888389/163840000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov311 hρ hρr (by linarith) hc

theorem cov309 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357625457/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178820539/163840000 : ℝ) with hb | hb
  · exact ival (357625457/327680000 : ℝ) (178820539/163840000 : ℝ) (993792399/327680000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov310 hρ hρr (by linarith) hc

theorem cov308 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89402459/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357625457/327680000 : ℝ) with hb | hb
  · exact ival (89402459/81920000 : ℝ) (357625457/327680000 : ℝ) (49690401/16384000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov309 hρ hρr (by linarith) hc

theorem cov307 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71518843/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89402459/81920000 : ℝ) with hb | hb
  · exact ival (71518843/65536000 : ℝ) (89402459/81920000 : ℝ) (993823641/327680000 : ℝ) (559/512 : ℝ) (1553/512 : ℝ) (439124241/5000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg38.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov308 hρ hρr (by linarith) hc

theorem cov306 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178789297/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71518843/65536000 : ℝ) with hb | hb
  · exact ival (178789297/163840000 : ℝ) (71518843/65536000 : ℝ) (496919631/163840000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov307 hρ hρr (by linarith) hc

theorem cov305 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357562973/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178789297/163840000 : ℝ) with hb | hb
  · exact ival (357562973/327680000 : ℝ) (178789297/163840000 : ℝ) (993854883/327680000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov306 hρ hρr (by linarith) hc

theorem cov304 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44693419/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357562973/327680000 : ℝ) with hb | hb
  · exact ival (44693419/40960000 : ℝ) (357562973/327680000 : ℝ) (124233813/40960000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov305 hρ hρr (by linarith) hc

theorem cov303 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357531731/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44693419/40960000 : ℝ) with hb | hb
  · exact ival (357531731/327680000 : ℝ) (44693419/40960000 : ℝ) (7951089/2621440 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov304 hρ hρr (by linarith) hc

theorem cov302 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35751611/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357531731/327680000 : ℝ) with hb | hb
  · exact ival (35751611/32768000 : ℝ) (357531731/327680000 : ℝ) (496950873/163840000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov303 hρ hρr (by linarith) hc

theorem cov301 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357500489/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35751611/32768000 : ℝ) with hb | hb
  · exact ival (357500489/327680000 : ℝ) (35751611/32768000 : ℝ) (993917367/327680000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov302 hρ hρr (by linarith) hc

theorem cov300 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89371217/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357500489/327680000 : ℝ) with hb | hb
  · exact ival (89371217/81920000 : ℝ) (357500489/327680000 : ℝ) (248483247/81920000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov301 hρ hρr (by linarith) hc

theorem cov299 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357469247/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89371217/81920000 : ℝ) with hb | hb
  · exact ival (357469247/327680000 : ℝ) (89371217/81920000 : ℝ) (993948609/327680000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov300 hρ hρr (by linarith) hc

theorem cov298 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178726813/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357469247/327680000 : ℝ) with hb | hb
  · exact ival (178726813/163840000 : ℝ) (357469247/327680000 : ℝ) (99396423/32768000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov299 hρ hρr (by linarith) hc

theorem cov297 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71487601/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178726813/163840000 : ℝ) with hb | hb
  · exact ival (71487601/65536000 : ℝ) (178726813/163840000 : ℝ) (993979851/327680000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov298 hρ hρr (by linarith) hc

theorem cov296 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22338899/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71487601/65536000 : ℝ) with hb | hb
  · exact ival (22338899/20480000 : ℝ) (71487601/65536000 : ℝ) (62124717/20480000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov297 hρ hρr (by linarith) hc

theorem cov295 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357406763/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22338899/20480000 : ℝ) with hb | hb
  · exact ival (357406763/327680000 : ℝ) (22338899/20480000 : ℝ) (994011093/327680000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov296 hρ hρr (by linarith) hc

theorem cov294 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178695571/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357406763/327680000 : ℝ) with hb | hb
  · exact ival (178695571/163840000 : ℝ) (357406763/327680000 : ℝ) (497013357/163840000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov295 hρ hρr (by linarith) hc

theorem cov293 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357375521/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178695571/163840000 : ℝ) with hb | hb
  · exact ival (357375521/327680000 : ℝ) (178695571/163840000 : ℝ) (198808467/65536000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov294 hρ hρr (by linarith) hc

theorem cov292 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3573599/3276800 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357375521/327680000 : ℝ) with hb | hb
  · exact ival (3573599/3276800 : ℝ) (357375521/327680000 : ℝ) (248514489/81920000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov293 hρ hρr (by linarith) hc

theorem cov291 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357344279/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3573599/3276800 : ℝ) with hb | hb
  · exact ival (357344279/327680000 : ℝ) (3573599/3276800 : ℝ) (994073577/327680000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov292 hρ hρr (by linarith) hc

theorem cov290 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178664329/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357344279/327680000 : ℝ) with hb | hb
  · exact ival (178664329/163840000 : ℝ) (357344279/327680000 : ℝ) (497044599/163840000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov291 hρ hρr (by linarith) hc

theorem cov289 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357313037/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178664329/163840000 : ℝ) with hb | hb
  · exact ival (357313037/327680000 : ℝ) (178664329/163840000 : ℝ) (994104819/327680000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov290 hρ hρr (by linarith) hc

theorem cov288 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44662177/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357313037/327680000 : ℝ) with hb | hb
  · exact ival (44662177/40960000 : ℝ) (357313037/327680000 : ℝ) (24853011/8192000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov289 hρ hρr (by linarith) hc

theorem cov287 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71456359/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44662177/40960000 : ℝ) with hb | hb
  · exact ival (71456359/65536000 : ℝ) (44662177/40960000 : ℝ) (994136061/327680000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov288 hρ hρr (by linarith) hc

theorem cov286 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178633087/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71456359/65536000 : ℝ) with hb | hb
  · exact ival (178633087/163840000 : ℝ) (71456359/65536000 : ℝ) (497075841/163840000 : ℝ) (1117/1024 : ℝ) (1553/512 : ℝ) (173859987/2000000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg37.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov287 hρ hρr (by linarith) hc

theorem cov285 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357250553/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178633087/163840000 : ℝ) with hb | hb
  · exact ival (357250553/327680000 : ℝ) (178633087/163840000 : ℝ) (994167303/327680000 : ℝ) (279/256 : ℝ) (1553/512 : ℝ) (53771461/625000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov286 hρ hρr (by linarith) hc

theorem cov284 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89308733/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357250553/327680000 : ℝ) with hb | hb
  · exact ival (89308733/81920000 : ℝ) (357250553/327680000 : ℝ) (248545731/81920000 : ℝ) (279/256 : ℝ) (1553/512 : ℝ) (53771461/625000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov285 hρ hρr (by linarith) hc

theorem cov283 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357219311/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89308733/81920000 : ℝ) with hb | hb
  · exact ival (357219311/327680000 : ℝ) (89308733/81920000 : ℝ) (198839709/65536000 : ℝ) (279/256 : ℝ) (1553/512 : ℝ) (53771461/625000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov284 hρ hρr (by linarith) hc

theorem cov282 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35720369/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357219311/327680000 : ℝ) with hb | hb
  · exact ival (35720369/32768000 : ℝ) (357219311/327680000 : ℝ) (497107083/163840000 : ℝ) (279/256 : ℝ) (1553/512 : ℝ) (53771461/625000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov283 hρ hρr (by linarith) hc

theorem cov281 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357188069/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35720369/32768000 : ℝ) with hb | hb
  · exact ival (357188069/327680000 : ℝ) (35720369/32768000 : ℝ) (994229787/327680000 : ℝ) (279/256 : ℝ) (1553/512 : ℝ) (53771461/625000000 : ℝ) (1387023997/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg51.1 (by norm_num) (by norm_num)
  · exact cov282 hρ hρr (by linarith) hc

theorem cov280 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11161639/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357188069/327680000 : ℝ) with hb | hb
  · exact ival (11161639/10240000 : ℝ) (357188069/327680000 : ℝ) (31070169/10240000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov281 hρ hρr (by linarith) hc

theorem cov279 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357156827/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11161639/10240000 : ℝ) with hb | hb
  · exact ival (357156827/327680000 : ℝ) (11161639/10240000 : ℝ) (994261029/327680000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov280 hρ hρr (by linarith) hc

theorem cov278 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178570603/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357156827/327680000 : ℝ) with hb | hb
  · exact ival (178570603/163840000 : ℝ) (357156827/327680000 : ℝ) (19885533/6553600 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov279 hρ hρr (by linarith) hc

theorem cov277 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71425117/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178570603/163840000 : ℝ) with hb | hb
  · exact ival (71425117/65536000 : ℝ) (178570603/163840000 : ℝ) (994292271/327680000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov278 hρ hρr (by linarith) hc

theorem cov276 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89277491/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71425117/65536000 : ℝ) with hb | hb
  · exact ival (89277491/81920000 : ℝ) (71425117/65536000 : ℝ) (248576973/81920000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov277 hρ hρr (by linarith) hc

theorem cov275 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357094343/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89277491/81920000 : ℝ) with hb | hb
  · exact ival (357094343/327680000 : ℝ) (89277491/81920000 : ℝ) (994323513/327680000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov276 hρ hρr (by linarith) hc

theorem cov274 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178539361/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357094343/327680000 : ℝ) with hb | hb
  · exact ival (178539361/163840000 : ℝ) (357094343/327680000 : ℝ) (497169567/163840000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov275 hρ hρr (by linarith) hc

theorem cov273 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357063101/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178539361/163840000 : ℝ) with hb | hb
  · exact ival (357063101/327680000 : ℝ) (178539361/163840000 : ℝ) (198870951/65536000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov274 hρ hρr (by linarith) hc

theorem cov272 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8926187/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357063101/327680000 : ℝ) with hb | hb
  · exact ival (8926187/8192000 : ℝ) (357063101/327680000 : ℝ) (124296297/40960000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov273 hρ hρr (by linarith) hc

theorem cov271 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357031859/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8926187/8192000 : ℝ) with hb | hb
  · exact ival (357031859/327680000 : ℝ) (8926187/8192000 : ℝ) (994385997/327680000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov272 hρ hρr (by linarith) hc

theorem cov270 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178508119/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357031859/327680000 : ℝ) with hb | hb
  · exact ival (178508119/163840000 : ℝ) (357031859/327680000 : ℝ) (497200809/163840000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov271 hρ hρr (by linarith) hc

theorem cov269 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (357000617/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178508119/163840000 : ℝ) with hb | hb
  · exact ival (357000617/327680000 : ℝ) (178508119/163840000 : ℝ) (994417239/327680000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov270 hρ hρr (by linarith) hc

theorem cov268 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89246249/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (357000617/327680000 : ℝ) with hb | hb
  · exact ival (89246249/81920000 : ℝ) (357000617/327680000 : ℝ) (49721643/16384000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov269 hρ hρr (by linarith) hc

theorem cov267 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (571151/524288 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89246249/81920000 : ℝ) with hb | hb
  · exact ival (571151/524288 : ℝ) (89246249/81920000 : ℝ) (994448481/327680000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov268 hρ hρr (by linarith) hc

theorem cov266 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178476877/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (571151/524288 : ℝ) with hb | hb
  · exact ival (178476877/163840000 : ℝ) (571151/524288 : ℝ) (497232051/163840000 : ℝ) (279/256 : ℝ) (777/256 : ℝ) (53771461/625000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg36.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov267 hρ hρr (by linarith) hc

theorem cov265 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356938133/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178476877/163840000 : ℝ) with hb | hb
  · exact ival (356938133/327680000 : ℝ) (178476877/163840000 : ℝ) (994479723/327680000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov266 hρ hρr (by linarith) hc

theorem cov264 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22307657/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356938133/327680000 : ℝ) with hb | hb
  · exact ival (22307657/20480000 : ℝ) (356938133/327680000 : ℝ) (62155959/20480000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov265 hρ hρr (by linarith) hc

theorem cov263 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356906891/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22307657/20480000 : ℝ) with hb | hb
  · exact ival (356906891/327680000 : ℝ) (22307657/20480000 : ℝ) (198902193/65536000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov264 hρ hρr (by linarith) hc

theorem cov262 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35689127/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356906891/327680000 : ℝ) with hb | hb
  · exact ival (35689127/32768000 : ℝ) (356906891/327680000 : ℝ) (497263293/163840000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov263 hρ hρr (by linarith) hc

theorem cov261 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356875649/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35689127/32768000 : ℝ) with hb | hb
  · exact ival (356875649/327680000 : ℝ) (35689127/32768000 : ℝ) (994542207/327680000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov262 hρ hρr (by linarith) hc

theorem cov260 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89215007/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356875649/327680000 : ℝ) with hb | hb
  · exact ival (89215007/81920000 : ℝ) (356875649/327680000 : ℝ) (248639457/81920000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov261 hρ hρr (by linarith) hc

theorem cov259 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356844407/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89215007/81920000 : ℝ) with hb | hb
  · exact ival (356844407/327680000 : ℝ) (89215007/81920000 : ℝ) (994573449/327680000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov260 hρ hρr (by linarith) hc

theorem cov258 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178414393/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356844407/327680000 : ℝ) with hb | hb
  · exact ival (178414393/163840000 : ℝ) (356844407/327680000 : ℝ) (99458907/32768000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov259 hρ hρr (by linarith) hc

theorem cov257 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71362633/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178414393/163840000 : ℝ) with hb | hb
  · exact ival (71362633/65536000 : ℝ) (178414393/163840000 : ℝ) (994604691/327680000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov258 hρ hρr (by linarith) hc

theorem cov256 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44599693/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71362633/65536000 : ℝ) with hb | hb
  · exact ival (44599693/40960000 : ℝ) (71362633/65536000 : ℝ) (124327539/40960000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov257 hρ hρr (by linarith) hc

theorem cov255 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356781923/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44599693/40960000 : ℝ) with hb | hb
  · exact ival (356781923/327680000 : ℝ) (44599693/40960000 : ℝ) (994635933/327680000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov256 hρ hρr (by linarith) hc

theorem cov254 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178383151/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356781923/327680000 : ℝ) with hb | hb
  · exact ival (178383151/163840000 : ℝ) (356781923/327680000 : ℝ) (497325777/163840000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov255 hρ hρr (by linarith) hc

theorem cov253 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356750681/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178383151/163840000 : ℝ) with hb | hb
  · exact ival (356750681/327680000 : ℝ) (178383151/163840000 : ℝ) (39786687/13107200 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov254 hρ hρr (by linarith) hc

theorem cov252 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17836753/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356750681/327680000 : ℝ) with hb | hb
  · exact ival (17836753/16384000 : ℝ) (356750681/327680000 : ℝ) (248670699/81920000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov253 hρ hρr (by linarith) hc

theorem cov251 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356719439/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17836753/16384000 : ℝ) with hb | hb
  · exact ival (356719439/327680000 : ℝ) (17836753/16384000 : ℝ) (994698417/327680000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov252 hρ hρr (by linarith) hc

theorem cov250 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178351909/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356719439/327680000 : ℝ) with hb | hb
  · exact ival (178351909/163840000 : ℝ) (356719439/327680000 : ℝ) (497357019/163840000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov251 hρ hρr (by linarith) hc

theorem cov249 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356688197/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178351909/163840000 : ℝ) with hb | hb
  · exact ival (356688197/327680000 : ℝ) (178351909/163840000 : ℝ) (994729659/327680000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov250 hρ hρr (by linarith) hc

theorem cov248 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5573009/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356688197/327680000 : ℝ) with hb | hb
  · exact ival (5573009/5120000 : ℝ) (356688197/327680000 : ℝ) (3108579/1024000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov249 hρ hρr (by linarith) hc

theorem cov247 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71331391/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5573009/5120000 : ℝ) with hb | hb
  · exact ival (71331391/65536000 : ℝ) (5573009/5120000 : ℝ) (994760901/327680000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov248 hρ hρr (by linarith) hc

theorem cov246 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178320667/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71331391/65536000 : ℝ) with hb | hb
  · exact ival (178320667/163840000 : ℝ) (71331391/65536000 : ℝ) (497388261/163840000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov247 hρ hρr (by linarith) hc

theorem cov245 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356625713/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178320667/163840000 : ℝ) with hb | hb
  · exact ival (356625713/327680000 : ℝ) (178320667/163840000 : ℝ) (994792143/327680000 : ℝ) (1115/1024 : ℝ) (777/256 : ℝ) (170275757/2000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg35.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov246 hρ hρr (by linarith) hc

theorem cov244 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89152523/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356625713/327680000 : ℝ) with hb | hb
  · exact ival (89152523/81920000 : ℝ) (356625713/327680000 : ℝ) (248701941/81920000 : ℝ) (557/512 : ℝ) (777/256 : ℝ) (842406151/10000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov245 hρ hρr (by linarith) hc

theorem cov243 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356594471/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89152523/81920000 : ℝ) with hb | hb
  · exact ival (356594471/327680000 : ℝ) (89152523/81920000 : ℝ) (198964677/65536000 : ℝ) (557/512 : ℝ) (777/256 : ℝ) (842406151/10000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov244 hρ hρr (by linarith) hc

theorem cov242 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7131577/6553600 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356594471/327680000 : ℝ) with hb | hb
  · exact ival (7131577/6553600 : ℝ) (356594471/327680000 : ℝ) (497419503/163840000 : ℝ) (557/512 : ℝ) (777/256 : ℝ) (842406151/10000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov243 hρ hρr (by linarith) hc

theorem cov241 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356563229/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7131577/6553600 : ℝ) with hb | hb
  · exact ival (356563229/327680000 : ℝ) (7131577/6553600 : ℝ) (994854627/327680000 : ℝ) (557/512 : ℝ) (777/256 : ℝ) (842406151/10000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov242 hρ hρr (by linarith) hc

theorem cov240 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44568451/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356563229/327680000 : ℝ) with hb | hb
  · exact ival (44568451/40960000 : ℝ) (356563229/327680000 : ℝ) (124358781/40960000 : ℝ) (557/512 : ℝ) (777/256 : ℝ) (842406151/10000000000 : ℝ) (5551314527/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg52.1 (by norm_num) (by norm_num)
  · exact cov241 hρ hρr (by linarith) hc

theorem cov239 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356531987/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44568451/40960000 : ℝ) with hb | hb
  · exact ival (356531987/327680000 : ℝ) (44568451/40960000 : ℝ) (994885869/327680000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov240 hρ hρr (by linarith) hc

theorem cov238 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178258183/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356531987/327680000 : ℝ) with hb | hb
  · exact ival (178258183/163840000 : ℝ) (356531987/327680000 : ℝ) (99490149/32768000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov239 hρ hρr (by linarith) hc

theorem cov237 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71300149/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178258183/163840000 : ℝ) with hb | hb
  · exact ival (71300149/65536000 : ℝ) (178258183/163840000 : ℝ) (994917111/327680000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov238 hρ hρr (by linarith) hc

theorem cov236 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89121281/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71300149/65536000 : ℝ) with hb | hb
  · exact ival (89121281/81920000 : ℝ) (71300149/65536000 : ℝ) (248733183/81920000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov237 hρ hρr (by linarith) hc

theorem cov235 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356469503/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89121281/81920000 : ℝ) with hb | hb
  · exact ival (356469503/327680000 : ℝ) (89121281/81920000 : ℝ) (994948353/327680000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov236 hρ hρr (by linarith) hc

theorem cov234 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178226941/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356469503/327680000 : ℝ) with hb | hb
  · exact ival (178226941/163840000 : ℝ) (356469503/327680000 : ℝ) (497481987/163840000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov235 hρ hρr (by linarith) hc

theorem cov233 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356438261/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178226941/163840000 : ℝ) with hb | hb
  · exact ival (356438261/327680000 : ℝ) (178226941/163840000 : ℝ) (198995919/65536000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov234 hρ hρr (by linarith) hc

theorem cov232 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4455283/4096000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356438261/327680000 : ℝ) with hb | hb
  · exact ival (4455283/4096000 : ℝ) (356438261/327680000 : ℝ) (62187201/20480000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov233 hρ hρr (by linarith) hc

theorem cov231 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356407019/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4455283/4096000 : ℝ) with hb | hb
  · exact ival (356407019/327680000 : ℝ) (4455283/4096000 : ℝ) (995010837/327680000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov232 hρ hρr (by linarith) hc

theorem cov230 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178195699/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356407019/327680000 : ℝ) with hb | hb
  · exact ival (178195699/163840000 : ℝ) (356407019/327680000 : ℝ) (497513229/163840000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov231 hρ hρr (by linarith) hc

theorem cov229 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356375777/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178195699/163840000 : ℝ) with hb | hb
  · exact ival (356375777/327680000 : ℝ) (178195699/163840000 : ℝ) (995042079/327680000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov230 hρ hρr (by linarith) hc

theorem cov228 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89090039/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356375777/327680000 : ℝ) with hb | hb
  · exact ival (89090039/81920000 : ℝ) (356375777/327680000 : ℝ) (9950577/3276800 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov229 hρ hρr (by linarith) hc

theorem cov227 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71268907/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89090039/81920000 : ℝ) with hb | hb
  · exact ival (71268907/65536000 : ℝ) (89090039/81920000 : ℝ) (995073321/327680000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov228 hρ hρr (by linarith) hc

theorem cov226 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178164457/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71268907/65536000 : ℝ) with hb | hb
  · exact ival (178164457/163840000 : ℝ) (71268907/65536000 : ℝ) (497544471/163840000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov227 hρ hρr (by linarith) hc

theorem cov225 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356313293/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178164457/163840000 : ℝ) with hb | hb
  · exact ival (356313293/327680000 : ℝ) (178164457/163840000 : ℝ) (995104563/327680000 : ℝ) (557/512 : ℝ) (1555/512 : ℝ) (842406151/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov226 hρ hρr (by linarith) hc

theorem cov224 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44537209/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356313293/327680000 : ℝ) with hb | hb
  · exact ival (44537209/40960000 : ℝ) (356313293/327680000 : ℝ) (124390023/40960000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov225 hρ hρr (by linarith) hc

theorem cov223 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356282051/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44537209/40960000 : ℝ) with hb | hb
  · exact ival (356282051/327680000 : ℝ) (44537209/40960000 : ℝ) (199027161/65536000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov224 hρ hρr (by linarith) hc

theorem cov222 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35626643/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356282051/327680000 : ℝ) with hb | hb
  · exact ival (35626643/32768000 : ℝ) (356282051/327680000 : ℝ) (497575713/163840000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov223 hρ hρr (by linarith) hc

theorem cov221 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356250809/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35626643/32768000 : ℝ) with hb | hb
  · exact ival (356250809/327680000 : ℝ) (35626643/32768000 : ℝ) (995167047/327680000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov222 hρ hρr (by linarith) hc

theorem cov220 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89058797/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356250809/327680000 : ℝ) with hb | hb
  · exact ival (89058797/81920000 : ℝ) (356250809/327680000 : ℝ) (248795667/81920000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov221 hρ hρr (by linarith) hc

theorem cov219 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356219567/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89058797/81920000 : ℝ) with hb | hb
  · exact ival (356219567/327680000 : ℝ) (89058797/81920000 : ℝ) (995198289/327680000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov220 hρ hρr (by linarith) hc

theorem cov218 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178101973/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356219567/327680000 : ℝ) with hb | hb
  · exact ival (178101973/163840000 : ℝ) (356219567/327680000 : ℝ) (99521391/32768000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov219 hρ hρr (by linarith) hc

theorem cov217 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14247533/13107200 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178101973/163840000 : ℝ) with hb | hb
  · exact ival (14247533/13107200 : ℝ) (178101973/163840000 : ℝ) (995229531/327680000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov218 hρ hρr (by linarith) hc

theorem cov216 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11130397/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14247533/13107200 : ℝ) with hb | hb
  · exact ival (11130397/10240000 : ℝ) (14247533/13107200 : ℝ) (31101411/10240000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov217 hρ hρr (by linarith) hc

theorem cov215 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356157083/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11130397/10240000 : ℝ) with hb | hb
  · exact ival (356157083/327680000 : ℝ) (11130397/10240000 : ℝ) (995260773/327680000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov216 hρ hρr (by linarith) hc

theorem cov214 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178070731/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356157083/327680000 : ℝ) with hb | hb
  · exact ival (178070731/163840000 : ℝ) (356157083/327680000 : ℝ) (497638197/163840000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov215 hρ hρr (by linarith) hc

theorem cov213 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356125841/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178070731/163840000 : ℝ) with hb | hb
  · exact ival (356125841/327680000 : ℝ) (178070731/163840000 : ℝ) (199058403/65536000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov214 hρ hρr (by linarith) hc

theorem cov212 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17805511/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356125841/327680000 : ℝ) with hb | hb
  · exact ival (17805511/16384000 : ℝ) (356125841/327680000 : ℝ) (248826909/81920000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov213 hρ hρr (by linarith) hc

theorem cov211 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356094599/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17805511/16384000 : ℝ) with hb | hb
  · exact ival (356094599/327680000 : ℝ) (17805511/16384000 : ℝ) (995323257/327680000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov212 hρ hρr (by linarith) hc

theorem cov210 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178039489/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356094599/327680000 : ℝ) with hb | hb
  · exact ival (178039489/163840000 : ℝ) (356094599/327680000 : ℝ) (497669439/163840000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov211 hρ hρr (by linarith) hc

theorem cov209 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (356063357/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178039489/163840000 : ℝ) with hb | hb
  · exact ival (356063357/327680000 : ℝ) (178039489/163840000 : ℝ) (995354499/327680000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov210 hρ hρr (by linarith) hc

theorem cov208 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44505967/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (356063357/327680000 : ℝ) with hb | hb
  · exact ival (44505967/40960000 : ℝ) (356063357/327680000 : ℝ) (24884253/8192000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov209 hρ hρr (by linarith) hc

theorem cov207 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (71206423/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44505967/40960000 : ℝ) with hb | hb
  · exact ival (71206423/65536000 : ℝ) (44505967/40960000 : ℝ) (995385741/327680000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov208 hρ hρr (by linarith) hc

theorem cov206 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (178008247/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (71206423/65536000 : ℝ) with hb | hb
  · exact ival (178008247/163840000 : ℝ) (71206423/65536000 : ℝ) (497700681/163840000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov207 hρ hρr (by linarith) hc

theorem cov205 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88996313/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (178008247/163840000 : ℝ) with hb | hb
  · exact ival (88996313/81920000 : ℝ) (178008247/163840000 : ℝ) (248858151/81920000 : ℝ) (1113/1024 : ℝ) (1555/512 : ℝ) (833425459/10000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg33.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov206 hρ hρr (by linarith) hc

theorem cov204 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35595401/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88996313/81920000 : ℝ) with hb | hb
  · exact ival (35595401/32768000 : ℝ) (88996313/81920000 : ℝ) (497731923/163840000 : ℝ) (139/128 : ℝ) (1555/512 : ℝ) (412218347/5000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg32.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov205 hρ hρr (by linarith) hc

theorem cov203 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22245173/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35595401/32768000 : ℝ) with hb | hb
  · exact ival (22245173/20480000 : ℝ) (35595401/32768000 : ℝ) (62218443/20480000 : ℝ) (139/128 : ℝ) (1555/512 : ℝ) (412218347/5000000000 : ℝ) (11109061991/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg32.2 lg53.1 (by norm_num) (by norm_num)
  · exact cov204 hρ hρr (by linarith) hc

theorem cov202 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177945763/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22245173/20480000 : ℝ) with hb | hb
  · exact ival (177945763/163840000 : ℝ) (22245173/20480000 : ℝ) (99552633/32768000 : ℝ) (139/128 : ℝ) (389/128 : ℝ) (412218347/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg32.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov203 hρ hρr (by linarith) hc

theorem cov201 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88965071/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177945763/163840000 : ℝ) with hb | hb
  · exact ival (88965071/81920000 : ℝ) (177945763/163840000 : ℝ) (248889393/81920000 : ℝ) (139/128 : ℝ) (389/128 : ℝ) (412218347/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg32.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov202 hρ hρr (by linarith) hc

theorem cov200 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177914521/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88965071/81920000 : ℝ) with hb | hb
  · exact ival (177914521/163840000 : ℝ) (88965071/81920000 : ℝ) (497794407/163840000 : ℝ) (139/128 : ℝ) (389/128 : ℝ) (412218347/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg32.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov201 hρ hρr (by linarith) hc

theorem cov199 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1778989/1638400 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177914521/163840000 : ℝ) with hb | hb
  · exact ival (1778989/1638400 : ℝ) (177914521/163840000 : ℝ) (124452507/40960000 : ℝ) (139/128 : ℝ) (389/128 : ℝ) (412218347/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg32.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov200 hρ hρr (by linarith) hc

theorem cov198 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177883279/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1778989/1638400 : ℝ) with hb | hb
  · exact ival (177883279/163840000 : ℝ) (1778989/1638400 : ℝ) (497825649/163840000 : ℝ) (139/128 : ℝ) (389/128 : ℝ) (412218347/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg32.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov199 hρ hρr (by linarith) hc

theorem cov197 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88933829/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177883279/163840000 : ℝ) with hb | hb
  · exact ival (88933829/81920000 : ℝ) (177883279/163840000 : ℝ) (49784127/16384000 : ℝ) (139/128 : ℝ) (389/128 : ℝ) (412218347/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg32.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov198 hρ hρr (by linarith) hc

theorem cov196 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177852037/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88933829/81920000 : ℝ) with hb | hb
  · exact ival (177852037/163840000 : ℝ) (88933829/81920000 : ℝ) (497856891/163840000 : ℝ) (139/128 : ℝ) (389/128 : ℝ) (412218347/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg32.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov197 hρ hρr (by linarith) hc

theorem cov195 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1389347/1280000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177852037/163840000 : ℝ) with hb | hb
  · exact ival (1389347/1280000 : ℝ) (177852037/163840000 : ℝ) (3889629/1280000 : ℝ) (139/128 : ℝ) (389/128 : ℝ) (412218347/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg32.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov196 hρ hρr (by linarith) hc

theorem cov194 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35564159/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1389347/1280000 : ℝ) with hb | hb
  · exact ival (35564159/32768000 : ℝ) (1389347/1280000 : ℝ) (497888133/163840000 : ℝ) (1111/1024 : ℝ) (389/128 : ℝ) (407719921/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov195 hρ hρr (by linarith) hc

theorem cov193 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88902587/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35564159/32768000 : ℝ) with hb | hb
  · exact ival (88902587/81920000 : ℝ) (35564159/32768000 : ℝ) (248951877/81920000 : ℝ) (1111/1024 : ℝ) (389/128 : ℝ) (407719921/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov194 hρ hρr (by linarith) hc

theorem cov192 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177789553/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88902587/81920000 : ℝ) with hb | hb
  · exact ival (177789553/163840000 : ℝ) (88902587/81920000 : ℝ) (796671/262144 : ℝ) (1111/1024 : ℝ) (389/128 : ℝ) (407719921/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov193 hρ hρr (by linarith) hc

theorem cov191 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44443483/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177789553/163840000 : ℝ) with hb | hb
  · exact ival (44443483/40960000 : ℝ) (177789553/163840000 : ℝ) (124483749/40960000 : ℝ) (1111/1024 : ℝ) (389/128 : ℝ) (407719921/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov192 hρ hρr (by linarith) hc

theorem cov190 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177758311/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44443483/40960000 : ℝ) with hb | hb
  · exact ival (177758311/163840000 : ℝ) (44443483/40960000 : ℝ) (497950617/163840000 : ℝ) (1111/1024 : ℝ) (389/128 : ℝ) (407719921/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov191 hρ hρr (by linarith) hc

theorem cov189 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17774269/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177758311/163840000 : ℝ) with hb | hb
  · exact ival (17774269/16384000 : ℝ) (177758311/163840000 : ℝ) (248983119/81920000 : ℝ) (1111/1024 : ℝ) (389/128 : ℝ) (407719921/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov190 hρ hρr (by linarith) hc

theorem cov188 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177727069/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17774269/16384000 : ℝ) with hb | hb
  · exact ival (177727069/163840000 : ℝ) (17774269/16384000 : ℝ) (497981859/163840000 : ℝ) (1111/1024 : ℝ) (389/128 : ℝ) (407719921/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov189 hρ hρr (by linarith) hc

theorem cov187 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22213931/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177727069/163840000 : ℝ) with hb | hb
  · exact ival (22213931/20480000 : ℝ) (177727069/163840000 : ℝ) (12449937/4096000 : ℝ) (1111/1024 : ℝ) (389/128 : ℝ) (407719921/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov188 hρ hρr (by linarith) hc

theorem cov186 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177695827/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22213931/20480000 : ℝ) with hb | hb
  · exact ival (177695827/163840000 : ℝ) (22213931/20480000 : ℝ) (498013101/163840000 : ℝ) (1111/1024 : ℝ) (389/128 : ℝ) (407719921/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov187 hρ hρr (by linarith) hc

theorem cov185 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88840103/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177695827/163840000 : ℝ) with hb | hb
  · exact ival (88840103/81920000 : ℝ) (177695827/163840000 : ℝ) (249014361/81920000 : ℝ) (1111/1024 : ℝ) (389/128 : ℝ) (407719921/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov186 hρ hρr (by linarith) hc

theorem cov184 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35532917/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88840103/81920000 : ℝ) with hb | hb
  · exact ival (35532917/32768000 : ℝ) (88840103/81920000 : ℝ) (498044343/163840000 : ℝ) (1111/1024 : ℝ) (389/128 : ℝ) (407719921/5000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov185 hρ hρr (by linarith) hc

theorem cov183 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44412241/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35532917/32768000 : ℝ) with hb | hb
  · exact ival (44412241/40960000 : ℝ) (35532917/32768000 : ℝ) (124514991/40960000 : ℝ) (555/512 : ℝ) (389/128 : ℝ) (806434889/10000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg30.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov184 hρ hρr (by linarith) hc

theorem cov182 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177633343/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44412241/40960000 : ℝ) with hb | hb
  · exact ival (177633343/163840000 : ℝ) (44412241/40960000 : ℝ) (99615117/32768000 : ℝ) (555/512 : ℝ) (389/128 : ℝ) (806434889/10000000000 : ℝ) (1389436349/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg30.2 lg54.1 (by norm_num) (by norm_num)
  · exact cov183 hρ hρr (by linarith) hc

theorem cov181 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88808861/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177633343/163840000 : ℝ) with hb | hb
  · exact ival (88808861/81920000 : ℝ) (177633343/163840000 : ℝ) (249045603/81920000 : ℝ) (555/512 : ℝ) (1557/512 : ℝ) (806434889/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg30.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov182 hρ hρr (by linarith) hc

theorem cov180 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177602101/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88808861/81920000 : ℝ) with hb | hb
  · exact ival (177602101/163840000 : ℝ) (88808861/81920000 : ℝ) (498106827/163840000 : ℝ) (555/512 : ℝ) (1557/512 : ℝ) (806434889/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg30.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov181 hρ hρr (by linarith) hc

theorem cov179 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2219831/2048000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177602101/163840000 : ℝ) with hb | hb
  · exact ival (2219831/2048000 : ℝ) (177602101/163840000 : ℝ) (31132653/10240000 : ℝ) (555/512 : ℝ) (1557/512 : ℝ) (806434889/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg30.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov180 hρ hρr (by linarith) hc

theorem cov178 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177570859/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2219831/2048000 : ℝ) with hb | hb
  · exact ival (177570859/163840000 : ℝ) (2219831/2048000 : ℝ) (498138069/163840000 : ℝ) (555/512 : ℝ) (1557/512 : ℝ) (806434889/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg30.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov179 hρ hρr (by linarith) hc

theorem cov177 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88777619/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177570859/163840000 : ℝ) with hb | hb
  · exact ival (88777619/81920000 : ℝ) (177570859/163840000 : ℝ) (49815369/16384000 : ℝ) (555/512 : ℝ) (1557/512 : ℝ) (806434889/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg30.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov178 hρ hρr (by linarith) hc

theorem cov176 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177539617/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88777619/81920000 : ℝ) with hb | hb
  · exact ival (177539617/163840000 : ℝ) (88777619/81920000 : ℝ) (498169311/163840000 : ℝ) (555/512 : ℝ) (1557/512 : ℝ) (806434889/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg30.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov177 hρ hρr (by linarith) hc

theorem cov175 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44380999/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177539617/163840000 : ℝ) with hb | hb
  · exact ival (44380999/40960000 : ℝ) (177539617/163840000 : ℝ) (124546233/40960000 : ℝ) (555/512 : ℝ) (1557/512 : ℝ) (806434889/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg30.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov176 hρ hρr (by linarith) hc

theorem cov174 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1420067/1310720 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44380999/40960000 : ℝ) with hb | hb
  · exact ival (1420067/1310720 : ℝ) (44380999/40960000 : ℝ) (498200553/163840000 : ℝ) (555/512 : ℝ) (1557/512 : ℝ) (806434889/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg30.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov175 hρ hρr (by linarith) hc

theorem cov173 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88746377/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1420067/1310720 : ℝ) with hb | hb
  · exact ival (88746377/81920000 : ℝ) (1420067/1310720 : ℝ) (249108087/81920000 : ℝ) (1109/1024 : ℝ) (1557/512 : ℝ) (797421819/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg29.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov174 hρ hρr (by linarith) hc

theorem cov172 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177477133/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88746377/81920000 : ℝ) with hb | hb
  · exact ival (177477133/163840000 : ℝ) (88746377/81920000 : ℝ) (99646359/32768000 : ℝ) (1109/1024 : ℝ) (1557/512 : ℝ) (797421819/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg29.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov173 hρ hρr (by linarith) hc

theorem cov171 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22182689/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177477133/163840000 : ℝ) with hb | hb
  · exact ival (22182689/20480000 : ℝ) (177477133/163840000 : ℝ) (62280927/20480000 : ℝ) (1109/1024 : ℝ) (1557/512 : ℝ) (797421819/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg29.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov172 hρ hρr (by linarith) hc

theorem cov170 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177445891/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22182689/20480000 : ℝ) with hb | hb
  · exact ival (177445891/163840000 : ℝ) (22182689/20480000 : ℝ) (498263037/163840000 : ℝ) (1109/1024 : ℝ) (1557/512 : ℝ) (797421819/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg29.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov171 hρ hρr (by linarith) hc

theorem cov169 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17743027/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177445891/163840000 : ℝ) with hb | hb
  · exact ival (17743027/16384000 : ℝ) (177445891/163840000 : ℝ) (249139329/81920000 : ℝ) (1109/1024 : ℝ) (1557/512 : ℝ) (797421819/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg29.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov170 hρ hρr (by linarith) hc

theorem cov168 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177414649/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17743027/16384000 : ℝ) with hb | hb
  · exact ival (177414649/163840000 : ℝ) (17743027/16384000 : ℝ) (498294279/163840000 : ℝ) (1109/1024 : ℝ) (1557/512 : ℝ) (797421819/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg29.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov169 hρ hρr (by linarith) hc

theorem cov167 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44349757/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177414649/163840000 : ℝ) with hb | hb
  · exact ival (44349757/40960000 : ℝ) (177414649/163840000 : ℝ) (4983099/1638400 : ℝ) (1109/1024 : ℝ) (1557/512 : ℝ) (797421819/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg29.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov168 hρ hρr (by linarith) hc

theorem cov166 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177383407/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44349757/40960000 : ℝ) with hb | hb
  · exact ival (177383407/163840000 : ℝ) (44349757/40960000 : ℝ) (498325521/163840000 : ℝ) (1109/1024 : ℝ) (1557/512 : ℝ) (797421819/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg29.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov167 hρ hρr (by linarith) hc

theorem cov165 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88683893/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177383407/163840000 : ℝ) with hb | hb
  · exact ival (88683893/81920000 : ℝ) (177383407/163840000 : ℝ) (249170571/81920000 : ℝ) (1109/1024 : ℝ) (1557/512 : ℝ) (797421819/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg29.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov166 hρ hρr (by linarith) hc

theorem cov164 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35470433/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88683893/81920000 : ℝ) with hb | hb
  · exact ival (35470433/32768000 : ℝ) (88683893/81920000 : ℝ) (498356763/163840000 : ℝ) (1109/1024 : ℝ) (1557/512 : ℝ) (797421819/10000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg29.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov165 hρ hρr (by linarith) hc

theorem cov163 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5541767/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35470433/32768000 : ℝ) with hb | hb
  · exact ival (5541767/5120000 : ℝ) (35470433/32768000 : ℝ) (15574137/5120000 : ℝ) (277/256 : ℝ) (1557/512 : ℝ) (394200309/5000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg28.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov164 hρ hρr (by linarith) hc

theorem cov162 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177320923/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5541767/5120000 : ℝ) with hb | hb
  · exact ival (177320923/163840000 : ℝ) (5541767/5120000 : ℝ) (99677601/32768000 : ℝ) (277/256 : ℝ) (1557/512 : ℝ) (394200309/5000000000 : ℝ) (11121915463/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg28.2 lg55.1 (by norm_num) (by norm_num)
  · exact cov163 hρ hρr (by linarith) hc

theorem cov161 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88652651/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177320923/163840000 : ℝ) with hb | hb
  · exact ival (88652651/81920000 : ℝ) (177320923/163840000 : ℝ) (249201813/81920000 : ℝ) (277/256 : ℝ) (779/256 : ℝ) (394200309/5000000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg28.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov162 hρ hρr (by linarith) hc

theorem cov160 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177289681/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88652651/81920000 : ℝ) with hb | hb
  · exact ival (177289681/163840000 : ℝ) (88652651/81920000 : ℝ) (498419247/163840000 : ℝ) (277/256 : ℝ) (779/256 : ℝ) (394200309/5000000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg28.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov161 hρ hρr (by linarith) hc

theorem cov159 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8863703/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177289681/163840000 : ℝ) with hb | hb
  · exact ival (8863703/8192000 : ℝ) (177289681/163840000 : ℝ) (124608717/40960000 : ℝ) (277/256 : ℝ) (779/256 : ℝ) (394200309/5000000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg28.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov160 hρ hρr (by linarith) hc

theorem cov158 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177258439/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8863703/8192000 : ℝ) with hb | hb
  · exact ival (177258439/163840000 : ℝ) (8863703/8192000 : ℝ) (498450489/163840000 : ℝ) (277/256 : ℝ) (779/256 : ℝ) (394200309/5000000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg28.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov159 hρ hρr (by linarith) hc

theorem cov157 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88621409/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177258439/163840000 : ℝ) with hb | hb
  · exact ival (88621409/81920000 : ℝ) (177258439/163840000 : ℝ) (49846611/16384000 : ℝ) (277/256 : ℝ) (779/256 : ℝ) (394200309/5000000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg28.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov158 hρ hρr (by linarith) hc

theorem cov156 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177227197/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88621409/81920000 : ℝ) with hb | hb
  · exact ival (177227197/163840000 : ℝ) (88621409/81920000 : ℝ) (498481731/163840000 : ℝ) (277/256 : ℝ) (779/256 : ℝ) (394200309/5000000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg28.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov157 hρ hρr (by linarith) hc

theorem cov155 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22151447/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177227197/163840000 : ℝ) with hb | hb
  · exact ival (22151447/20480000 : ℝ) (177227197/163840000 : ℝ) (62312169/20480000 : ℝ) (277/256 : ℝ) (779/256 : ℝ) (394200309/5000000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg28.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov156 hρ hρr (by linarith) hc

theorem cov154 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35439191/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22151447/20480000 : ℝ) with hb | hb
  · exact ival (35439191/32768000 : ℝ) (22151447/20480000 : ℝ) (498512973/163840000 : ℝ) (277/256 : ℝ) (779/256 : ℝ) (394200309/5000000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg28.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov155 hρ hρr (by linarith) hc

theorem cov153 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88590167/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35439191/32768000 : ℝ) with hb | hb
  · exact ival (88590167/81920000 : ℝ) (35439191/32768000 : ℝ) (249264297/81920000 : ℝ) (1107/1024 : ℝ) (779/256 : ℝ) (97421409/1250000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg27.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov154 hρ hρr (by linarith) hc

theorem cov152 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177164713/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88590167/81920000 : ℝ) with hb | hb
  · exact ival (177164713/163840000 : ℝ) (88590167/81920000 : ℝ) (99708843/32768000 : ℝ) (1107/1024 : ℝ) (779/256 : ℝ) (97421409/1250000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg27.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov153 hρ hρr (by linarith) hc

theorem cov151 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44287273/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177164713/163840000 : ℝ) with hb | hb
  · exact ival (44287273/40960000 : ℝ) (177164713/163840000 : ℝ) (124639959/40960000 : ℝ) (1107/1024 : ℝ) (779/256 : ℝ) (97421409/1250000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg27.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov152 hρ hρr (by linarith) hc

theorem cov150 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177133471/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44287273/40960000 : ℝ) with hb | hb
  · exact ival (177133471/163840000 : ℝ) (44287273/40960000 : ℝ) (498575457/163840000 : ℝ) (1107/1024 : ℝ) (779/256 : ℝ) (97421409/1250000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg27.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov151 hρ hρr (by linarith) hc

theorem cov149 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3542357/3276800 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177133471/163840000 : ℝ) with hb | hb
  · exact ival (3542357/3276800 : ℝ) (177133471/163840000 : ℝ) (249295539/81920000 : ℝ) (1107/1024 : ℝ) (779/256 : ℝ) (97421409/1250000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg27.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov150 hρ hρr (by linarith) hc

theorem cov148 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177102229/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3542357/3276800 : ℝ) with hb | hb
  · exact ival (177102229/163840000 : ℝ) (3542357/3276800 : ℝ) (498606699/163840000 : ℝ) (1107/1024 : ℝ) (779/256 : ℝ) (97421409/1250000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg27.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov149 hρ hρr (by linarith) hc

theorem cov147 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11067913/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177102229/163840000 : ℝ) with hb | hb
  · exact ival (11067913/10240000 : ℝ) (177102229/163840000 : ℝ) (6232779/2048000 : ℝ) (1107/1024 : ℝ) (779/256 : ℝ) (97421409/1250000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg27.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov148 hρ hρr (by linarith) hc

theorem cov146 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177070987/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11067913/10240000 : ℝ) with hb | hb
  · exact ival (177070987/163840000 : ℝ) (11067913/10240000 : ℝ) (498637941/163840000 : ℝ) (1107/1024 : ℝ) (779/256 : ℝ) (97421409/1250000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg27.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov147 hρ hρr (by linarith) hc

theorem cov145 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88527683/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177070987/163840000 : ℝ) with hb | hb
  · exact ival (88527683/81920000 : ℝ) (177070987/163840000 : ℝ) (249326781/81920000 : ℝ) (1107/1024 : ℝ) (779/256 : ℝ) (97421409/1250000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg27.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov146 hρ hρr (by linarith) hc

theorem cov144 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35407949/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88527683/81920000 : ℝ) with hb | hb
  · exact ival (35407949/32768000 : ℝ) (88527683/81920000 : ℝ) (498669183/163840000 : ℝ) (1107/1024 : ℝ) (779/256 : ℝ) (97421409/1250000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg27.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov145 hρ hρr (by linarith) hc

theorem cov143 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44256031/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35407949/32768000 : ℝ) with hb | hb
  · exact ival (44256031/40960000 : ℝ) (35407949/32768000 : ℝ) (124671201/40960000 : ℝ) (553/512 : ℝ) (779/256 : ℝ) (385166883/5000000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov144 hρ hρr (by linarith) hc

theorem cov142 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (177008503/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44256031/40960000 : ℝ) with hb | hb
  · exact ival (177008503/163840000 : ℝ) (44256031/40960000 : ℝ) (19948017/6553600 : ℝ) (553/512 : ℝ) (779/256 : ℝ) (385166883/5000000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov143 hρ hρr (by linarith) hc

theorem cov141 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88496441/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (177008503/163840000 : ℝ) with hb | hb
  · exact ival (88496441/81920000 : ℝ) (177008503/163840000 : ℝ) (249358023/81920000 : ℝ) (553/512 : ℝ) (779/256 : ℝ) (385166883/5000000000 : ℝ) (11128336009/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg56.1 (by norm_num) (by norm_num)
  · exact cov142 hρ hρr (by linarith) hc

theorem cov140 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (176977261/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88496441/81920000 : ℝ) with hb | hb
  · exact ival (176977261/163840000 : ℝ) (88496441/81920000 : ℝ) (498731667/163840000 : ℝ) (553/512 : ℝ) (1559/512 : ℝ) (385166883/5000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov141 hρ hρr (by linarith) hc

theorem cov139 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4424041/4096000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (176977261/163840000 : ℝ) with hb | hb
  · exact ival (4424041/4096000 : ℝ) (176977261/163840000 : ℝ) (62343411/20480000 : ℝ) (553/512 : ℝ) (1559/512 : ℝ) (385166883/5000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov140 hρ hρr (by linarith) hc

theorem cov138 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (176946019/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4424041/4096000 : ℝ) with hb | hb
  · exact ival (176946019/163840000 : ℝ) (4424041/4096000 : ℝ) (498762909/163840000 : ℝ) (553/512 : ℝ) (1559/512 : ℝ) (385166883/5000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov139 hρ hρr (by linarith) hc

theorem cov137 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88465199/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (176946019/163840000 : ℝ) with hb | hb
  · exact ival (88465199/81920000 : ℝ) (176946019/163840000 : ℝ) (49877853/16384000 : ℝ) (553/512 : ℝ) (1559/512 : ℝ) (385166883/5000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov138 hρ hρr (by linarith) hc

theorem cov136 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (176914777/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88465199/81920000 : ℝ) with hb | hb
  · exact ival (176914777/163840000 : ℝ) (88465199/81920000 : ℝ) (498794151/163840000 : ℝ) (553/512 : ℝ) (1559/512 : ℝ) (385166883/5000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov137 hρ hρr (by linarith) hc

theorem cov135 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44224789/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (176914777/163840000 : ℝ) with hb | hb
  · exact ival (44224789/40960000 : ℝ) (176914777/163840000 : ℝ) (124702443/40960000 : ℝ) (553/512 : ℝ) (1559/512 : ℝ) (385166883/5000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov136 hρ hρr (by linarith) hc

theorem cov134 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (35376707/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44224789/40960000 : ℝ) with hb | hb
  · exact ival (35376707/32768000 : ℝ) (44224789/40960000 : ℝ) (498825393/163840000 : ℝ) (553/512 : ℝ) (1559/512 : ℝ) (385166883/5000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov135 hρ hρr (by linarith) hc

theorem cov133 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88433957/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (35376707/32768000 : ℝ) with hb | hb
  · exact ival (88433957/81920000 : ℝ) (35376707/32768000 : ℝ) (249420507/81920000 : ℝ) (553/512 : ℝ) (1559/512 : ℝ) (385166883/5000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov134 hρ hρr (by linarith) hc

theorem cov132 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2763073/2560000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88433957/81920000 : ℝ) with hb | hb
  · exact ival (2763073/2560000 : ℝ) (88433957/81920000 : ℝ) (7794879/2560000 : ℝ) (1105/1024 : ℝ) (1559/512 : ℝ) (152257617/2000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg25.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov133 hρ hρr (by linarith) hc

theorem cov131 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17680543/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2763073/2560000 : ℝ) with hb | hb
  · exact ival (17680543/16384000 : ℝ) (2763073/2560000 : ℝ) (249451749/81920000 : ℝ) (1105/1024 : ℝ) (1559/512 : ℝ) (152257617/2000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg25.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov132 hρ hρr (by linarith) hc

theorem cov130 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44193547/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17680543/16384000 : ℝ) with hb | hb
  · exact ival (44193547/40960000 : ℝ) (17680543/16384000 : ℝ) (24946737/8192000 : ℝ) (1105/1024 : ℝ) (1559/512 : ℝ) (152257617/2000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg25.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov131 hρ hρr (by linarith) hc

theorem cov129 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88371473/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44193547/40960000 : ℝ) with hb | hb
  · exact ival (88371473/81920000 : ℝ) (44193547/40960000 : ℝ) (249482991/81920000 : ℝ) (1105/1024 : ℝ) (1559/512 : ℝ) (152257617/2000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg25.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov130 hρ hρr (by linarith) hc

theorem cov128 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22088963/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88371473/81920000 : ℝ) with hb | hb
  · exact ival (22088963/20480000 : ℝ) (88371473/81920000 : ℝ) (62374653/20480000 : ℝ) (1105/1024 : ℝ) (1559/512 : ℝ) (152257617/2000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg25.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov129 hρ hρr (by linarith) hc

theorem cov127 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88340231/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22088963/20480000 : ℝ) with hb | hb
  · exact ival (88340231/81920000 : ℝ) (22088963/20480000 : ℝ) (249514233/81920000 : ℝ) (69/64 : ℝ) (1559/512 : ℝ) (752234213/10000000000 : ℝ) (2226950487/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg24.2 lg57.1 (by norm_num) (by norm_num)
  · exact cov128 hρ hρr (by linarith) hc

theorem cov126 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8832461/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88340231/81920000 : ℝ) with hb | hb
  · exact ival (8832461/8192000 : ℝ) (88340231/81920000 : ℝ) (124764927/40960000 : ℝ) (69/64 : ℝ) (195/64 : ℝ) (752234213/10000000000 : ℝ) (11141164747/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg24.2 lg58.1 (by norm_num) (by norm_num)
  · exact cov127 hρ hρr (by linarith) hc

theorem cov125 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88308989/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8832461/8192000 : ℝ) with hb | hb
  · exact ival (88308989/81920000 : ℝ) (8832461/8192000 : ℝ) (9981819/3276800 : ℝ) (69/64 : ℝ) (195/64 : ℝ) (752234213/10000000000 : ℝ) (11141164747/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg24.2 lg58.1 (by norm_num) (by norm_num)
  · exact cov126 hρ hρr (by linarith) hc

theorem cov124 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11036671/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88308989/81920000 : ℝ) with hb | hb
  · exact ival (11036671/10240000 : ℝ) (88308989/81920000 : ℝ) (31195137/10240000 : ℝ) (69/64 : ℝ) (195/64 : ℝ) (752234213/10000000000 : ℝ) (11141164747/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg24.2 lg58.1 (by norm_num) (by norm_num)
  · exact cov125 hρ hρr (by linarith) hc

theorem cov123 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88277747/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11036671/10240000 : ℝ) with hb | hb
  · exact ival (88277747/81920000 : ℝ) (11036671/10240000 : ℝ) (249576717/81920000 : ℝ) (69/64 : ℝ) (195/64 : ℝ) (752234213/10000000000 : ℝ) (11141164747/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg24.2 lg58.1 (by norm_num) (by norm_num)
  · exact cov124 hρ hρr (by linarith) hc

theorem cov122 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44131063/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88277747/81920000 : ℝ) with hb | hb
  · exact ival (44131063/40960000 : ℝ) (88277747/81920000 : ℝ) (124796169/40960000 : ℝ) (1103/1024 : ℝ) (195/64 : ℝ) (371586069/5000000000 : ℝ) (11141164747/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg23.2 lg58.1 (by norm_num) (by norm_num)
  · exact cov123 hρ hρr (by linarith) hc

theorem cov121 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17649301/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44131063/40960000 : ℝ) with hb | hb
  · exact ival (17649301/16384000 : ℝ) (44131063/40960000 : ℝ) (249607959/81920000 : ℝ) (1103/1024 : ℝ) (195/64 : ℝ) (371586069/5000000000 : ℝ) (11141164747/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg23.2 lg58.1 (by norm_num) (by norm_num)
  · exact cov122 hρ hρr (by linarith) hc

theorem cov120 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22057721/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17649301/16384000 : ℝ) with hb | hb
  · exact ival (22057721/20480000 : ℝ) (17649301/16384000 : ℝ) (12481179/4096000 : ℝ) (1103/1024 : ℝ) (195/64 : ℝ) (371586069/5000000000 : ℝ) (11141164747/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg23.2 lg58.1 (by norm_num) (by norm_num)
  · exact cov121 hρ hρr (by linarith) hc

theorem cov119 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88215263/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22057721/20480000 : ℝ) with hb | hb
  · exact ival (88215263/81920000 : ℝ) (22057721/20480000 : ℝ) (249639201/81920000 : ℝ) (1103/1024 : ℝ) (195/64 : ℝ) (371586069/5000000000 : ℝ) (11141164747/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg23.2 lg58.1 (by norm_num) (by norm_num)
  · exact cov120 hρ hρr (by linarith) hc

theorem cov118 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44099821/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88215263/81920000 : ℝ) with hb | hb
  · exact ival (44099821/40960000 : ℝ) (88215263/81920000 : ℝ) (124827411/40960000 : ℝ) (1103/1024 : ℝ) (195/64 : ℝ) (371586069/5000000000 : ℝ) (11141164747/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg23.2 lg58.1 (by norm_num) (by norm_num)
  · exact cov119 hρ hρr (by linarith) hc

theorem cov117 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88184021/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44099821/40960000 : ℝ) with hb | hb
  · exact ival (88184021/81920000 : ℝ) (44099821/40960000 : ℝ) (249670443/81920000 : ℝ) (551/512 : ℝ) (195/64 : ℝ) (367050921/5000000000 : ℝ) (11141164747/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg22.2 lg58.1 (by norm_num) (by norm_num)
  · exact cov118 hρ hρr (by linarith) hc

theorem cov116 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (220421/204800 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88184021/81920000 : ℝ) with hb | hb
  · exact ival (220421/204800 : ℝ) (88184021/81920000 : ℝ) (15605379/5120000 : ℝ) (551/512 : ℝ) (1561/512 : ℝ) (367050921/5000000000 : ℝ) (222951459/200000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg22.2 lg59.1 (by norm_num) (by norm_num)
  · exact cov117 hρ hρr (by linarith) hc

theorem cov115 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88152779/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (220421/204800 : ℝ) with hb | hb
  · exact ival (88152779/81920000 : ℝ) (220421/204800 : ℝ) (49940337/16384000 : ℝ) (551/512 : ℝ) (1561/512 : ℝ) (367050921/5000000000 : ℝ) (222951459/200000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg22.2 lg59.1 (by norm_num) (by norm_num)
  · exact cov116 hρ hρr (by linarith) hc

theorem cov114 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44068579/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88152779/81920000 : ℝ) with hb | hb
  · exact ival (44068579/40960000 : ℝ) (88152779/81920000 : ℝ) (124858653/40960000 : ℝ) (551/512 : ℝ) (1561/512 : ℝ) (367050921/5000000000 : ℝ) (222951459/200000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg22.2 lg59.1 (by norm_num) (by norm_num)
  · exact cov115 hρ hρr (by linarith) hc

theorem cov113 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88121537/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44068579/40960000 : ℝ) with hb | hb
  · exact ival (88121537/81920000 : ℝ) (44068579/40960000 : ℝ) (249732927/81920000 : ℝ) (551/512 : ℝ) (1561/512 : ℝ) (367050921/5000000000 : ℝ) (222951459/200000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg22.2 lg59.1 (by norm_num) (by norm_num)
  · exact cov114 hρ hρr (by linarith) hc

theorem cov112 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22026479/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88121537/81920000 : ℝ) with hb | hb
  · exact ival (22026479/20480000 : ℝ) (88121537/81920000 : ℝ) (62437137/20480000 : ℝ) (551/512 : ℝ) (1561/512 : ℝ) (367050921/5000000000 : ℝ) (222951459/200000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg22.2 lg59.1 (by norm_num) (by norm_num)
  · exact cov113 hρ hρr (by linarith) hc

theorem cov111 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17618059/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22026479/20480000 : ℝ) with hb | hb
  · exact ival (17618059/16384000 : ℝ) (22026479/20480000 : ℝ) (249764169/81920000 : ℝ) (1101/1024 : ℝ) (1561/512 : ℝ) (45313957/625000000 : ℝ) (222951459/200000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg21.2 lg59.1 (by norm_num) (by norm_num)
  · exact cov112 hρ hρr (by linarith) hc

theorem cov110 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (44037337/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17618059/16384000 : ℝ) with hb | hb
  · exact ival (44037337/40960000 : ℝ) (17618059/16384000 : ℝ) (24977979/8192000 : ℝ) (1101/1024 : ℝ) (1561/512 : ℝ) (45313957/625000000 : ℝ) (222951459/200000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg21.2 lg59.1 (by norm_num) (by norm_num)
  · exact cov111 hρ hρr (by linarith) hc

theorem cov109 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88059053/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (44037337/40960000 : ℝ) with hb | hb
  · exact ival (88059053/81920000 : ℝ) (44037337/40960000 : ℝ) (249795411/81920000 : ℝ) (1101/1024 : ℝ) (1561/512 : ℝ) (45313957/625000000 : ℝ) (222951459/200000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg21.2 lg59.1 (by norm_num) (by norm_num)
  · exact cov110 hρ hρr (by linarith) hc

theorem cov108 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11005429/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88059053/81920000 : ℝ) with hb | hb
  · exact ival (11005429/10240000 : ℝ) (88059053/81920000 : ℝ) (31226379/10240000 : ℝ) (1101/1024 : ℝ) (1561/512 : ℝ) (45313957/625000000 : ℝ) (222951459/200000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg21.2 lg59.1 (by norm_num) (by norm_num)
  · exact cov109 hρ hρr (by linarith) hc

theorem cov107 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (88027811/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11005429/10240000 : ℝ) with hb | hb
  · exact ival (88027811/81920000 : ℝ) (11005429/10240000 : ℝ) (249826653/81920000 : ℝ) (1101/1024 : ℝ) (1561/512 : ℝ) (45313957/625000000 : ℝ) (222951459/200000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg21.2 lg59.1 (by norm_num) (by norm_num)
  · exact cov108 hρ hρr (by linarith) hc

theorem cov106 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8801219/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (88027811/81920000 : ℝ) with hb | hb
  · exact ival (8801219/8192000 : ℝ) (88027811/81920000 : ℝ) (124921137/40960000 : ℝ) (275/256 : ℝ) (781/256 : ℝ) (715936533/10000000000 : ℝ) (1394247131/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg20.2 lg60.1 (by norm_num) (by norm_num)
  · exact cov107 hρ hρr (by linarith) hc

theorem cov105 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (87996569/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8801219/8192000 : ℝ) with hb | hb
  · exact ival (87996569/81920000 : ℝ) (8801219/8192000 : ℝ) (49971579/16384000 : ℝ) (275/256 : ℝ) (781/256 : ℝ) (715936533/10000000000 : ℝ) (1394247131/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg20.2 lg60.1 (by norm_num) (by norm_num)
  · exact cov106 hρ hρr (by linarith) hc

theorem cov104 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21995237/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (87996569/81920000 : ℝ) with hb | hb
  · exact ival (21995237/20480000 : ℝ) (87996569/81920000 : ℝ) (62468379/20480000 : ℝ) (275/256 : ℝ) (781/256 : ℝ) (715936533/10000000000 : ℝ) (1394247131/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg20.2 lg60.1 (by norm_num) (by norm_num)
  · exact cov105 hρ hρr (by linarith) hc

theorem cov103 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (87965327/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21995237/20480000 : ℝ) with hb | hb
  · exact ival (87965327/81920000 : ℝ) (21995237/20480000 : ℝ) (249889137/81920000 : ℝ) (275/256 : ℝ) (781/256 : ℝ) (715936533/10000000000 : ℝ) (1394247131/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg20.2 lg60.1 (by norm_num) (by norm_num)
  · exact cov104 hρ hρr (by linarith) hc

theorem cov102 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43974853/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (87965327/81920000 : ℝ) with hb | hb
  · exact ival (43974853/40960000 : ℝ) (87965327/81920000 : ℝ) (124952379/40960000 : ℝ) (275/256 : ℝ) (781/256 : ℝ) (715936533/10000000000 : ℝ) (1394247131/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg20.2 lg60.1 (by norm_num) (by norm_num)
  · exact cov103 hρ hρr (by linarith) hc

theorem cov101 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17586817/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43974853/40960000 : ℝ) with hb | hb
  · exact ival (17586817/16384000 : ℝ) (43974853/40960000 : ℝ) (249920379/81920000 : ℝ) (1099/1024 : ℝ) (781/256 : ℝ) (706841489/10000000000 : ℝ) (1394247131/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg19.2 lg60.1 (by norm_num) (by norm_num)
  · exact cov102 hρ hρr (by linarith) hc

theorem cov100 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (686863/640000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17586817/16384000 : ℝ) with hb | hb
  · exact ival (686863/640000 : ℝ) (17586817/16384000 : ℝ) (15621/5120 : ℝ) (1099/1024 : ℝ) (781/256 : ℝ) (706841489/10000000000 : ℝ) (1394247131/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg19.2 lg60.1 (by norm_num) (by norm_num)
  · exact cov101 hρ hρr (by linarith) hc

theorem cov99 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (87902843/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (686863/640000 : ℝ) with hb | hb
  · exact ival (87902843/81920000 : ℝ) (686863/640000 : ℝ) (249951621/81920000 : ℝ) (1099/1024 : ℝ) (781/256 : ℝ) (706841489/10000000000 : ℝ) (1394247131/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg19.2 lg60.1 (by norm_num) (by norm_num)
  · exact cov100 hρ hρr (by linarith) hc

theorem cov98 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43943611/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (87902843/81920000 : ℝ) with hb | hb
  · exact ival (43943611/40960000 : ℝ) (87902843/81920000 : ℝ) (124983621/40960000 : ℝ) (1099/1024 : ℝ) (781/256 : ℝ) (706841489/10000000000 : ℝ) (1394247131/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg19.2 lg60.1 (by norm_num) (by norm_num)
  · exact cov99 hρ hρr (by linarith) hc

theorem cov97 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (87871601/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43943611/40960000 : ℝ) with hb | hb
  · exact ival (87871601/81920000 : ℝ) (43943611/40960000 : ℝ) (249982863/81920000 : ℝ) (1099/1024 : ℝ) (781/256 : ℝ) (706841489/10000000000 : ℝ) (1394247131/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg19.2 lg60.1 (by norm_num) (by norm_num)
  · exact cov98 hρ hρr (by linarith) hc

theorem cov96 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4392799/4096000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (87871601/81920000 : ℝ) with hb | hb
  · exact ival (4392799/4096000 : ℝ) (87871601/81920000 : ℝ) (62499621/20480000 : ℝ) (549/512 : ℝ) (781/256 : ℝ) (139547633/2000000000 : ℝ) (1394247131/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg18.2 lg60.1 (by norm_num) (by norm_num)
  · exact cov97 hρ hρr (by linarith) hc

theorem cov95 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (87840359/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4392799/4096000 : ℝ) with hb | hb
  · exact ival (87840359/81920000 : ℝ) (4392799/4096000 : ℝ) (50002821/16384000 : ℝ) (549/512 : ℝ) (1563/512 : ℝ) (139547633/2000000000 : ℝ) (11160377049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg18.2 lg61.1 (by norm_num) (by norm_num)
  · exact cov96 hρ hρr (by linarith) hc

theorem cov94 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43912369/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (87840359/81920000 : ℝ) with hb | hb
  · exact ival (43912369/40960000 : ℝ) (87840359/81920000 : ℝ) (125014863/40960000 : ℝ) (549/512 : ℝ) (1563/512 : ℝ) (139547633/2000000000 : ℝ) (11160377049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg18.2 lg61.1 (by norm_num) (by norm_num)
  · exact cov95 hρ hρr (by linarith) hc

theorem cov93 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (87809117/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43912369/40960000 : ℝ) with hb | hb
  · exact ival (87809117/81920000 : ℝ) (43912369/40960000 : ℝ) (250045347/81920000 : ℝ) (549/512 : ℝ) (1563/512 : ℝ) (139547633/2000000000 : ℝ) (11160377049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg18.2 lg61.1 (by norm_num) (by norm_num)
  · exact cov94 hρ hρr (by linarith) hc

theorem cov92 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10974187/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (87809117/81920000 : ℝ) with hb | hb
  · exact ival (10974187/10240000 : ℝ) (87809117/81920000 : ℝ) (31257621/10240000 : ℝ) (549/512 : ℝ) (1563/512 : ℝ) (139547633/2000000000 : ℝ) (11160377049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg18.2 lg61.1 (by norm_num) (by norm_num)
  · exact cov93 hρ hρr (by linarith) hc

theorem cov91 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (702223/655360 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10974187/10240000 : ℝ) with hb | hb
  · exact ival (702223/655360 : ℝ) (10974187/10240000 : ℝ) (250076589/81920000 : ℝ) (1097/1024 : ℝ) (1563/512 : ℝ) (172156637/2500000000 : ℝ) (11160377049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg17.2 lg61.1 (by norm_num) (by norm_num)
  · exact cov92 hρ hρr (by linarith) hc

theorem cov90 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43881127/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (702223/655360 : ℝ) with hb | hb
  · exact ival (43881127/40960000 : ℝ) (702223/655360 : ℝ) (25009221/8192000 : ℝ) (1097/1024 : ℝ) (1563/512 : ℝ) (172156637/2500000000 : ℝ) (11160377049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg17.2 lg61.1 (by norm_num) (by norm_num)
  · exact cov91 hρ hρr (by linarith) hc

theorem cov89 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (87746633/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43881127/40960000 : ℝ) with hb | hb
  · exact ival (87746633/81920000 : ℝ) (43881127/40960000 : ℝ) (250107831/81920000 : ℝ) (1097/1024 : ℝ) (1563/512 : ℝ) (172156637/2500000000 : ℝ) (11160377049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg17.2 lg61.1 (by norm_num) (by norm_num)
  · exact cov90 hρ hρr (by linarith) hc

theorem cov88 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21932753/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (87746633/81920000 : ℝ) with hb | hb
  · exact ival (21932753/20480000 : ℝ) (87746633/81920000 : ℝ) (62530863/20480000 : ℝ) (1097/1024 : ℝ) (1563/512 : ℝ) (172156637/2500000000 : ℝ) (11160377049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg17.2 lg61.1 (by norm_num) (by norm_num)
  · exact cov89 hρ hρr (by linarith) hc

theorem cov87 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (87715391/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21932753/20480000 : ℝ) with hb | hb
  · exact ival (87715391/81920000 : ℝ) (21932753/20480000 : ℝ) (250139073/81920000 : ℝ) (1097/1024 : ℝ) (1563/512 : ℝ) (172156637/2500000000 : ℝ) (11160377049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg17.2 lg61.1 (by norm_num) (by norm_num)
  · exact cov88 hρ hρr (by linarith) hc

theorem cov86 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8769977/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (87715391/81920000 : ℝ) with hb | hb
  · exact ival (8769977/8192000 : ℝ) (87715391/81920000 : ℝ) (125077347/40960000 : ℝ) (137/128 : ℝ) (1563/512 : ℝ) (33975331/500000000 : ℝ) (11160377049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg16.2 lg61.1 (by norm_num) (by norm_num)
  · exact cov87 hρ hρr (by linarith) hc

theorem cov85 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (87684149/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8769977/8192000 : ℝ) with hb | hb
  · exact ival (87684149/81920000 : ℝ) (8769977/8192000 : ℝ) (50034063/16384000 : ℝ) (137/128 : ℝ) (391/128 : ℝ) (33975331/500000000 : ℝ) (2233354591/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg16.2 lg62.1 (by norm_num) (by norm_num)
  · exact cov86 hρ hρr (by linarith) hc

theorem cov84 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5479283/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (87684149/81920000 : ℝ) with hb | hb
  · exact ival (5479283/5120000 : ℝ) (87684149/81920000 : ℝ) (15636621/5120000 : ℝ) (137/128 : ℝ) (391/128 : ℝ) (33975331/500000000 : ℝ) (2233354591/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg16.2 lg62.1 (by norm_num) (by norm_num)
  · exact cov85 hρ hρr (by linarith) hc

theorem cov83 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (87652907/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5479283/5120000 : ℝ) with hb | hb
  · exact ival (87652907/81920000 : ℝ) (5479283/5120000 : ℝ) (250201557/81920000 : ℝ) (137/128 : ℝ) (391/128 : ℝ) (33975331/500000000 : ℝ) (2233354591/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg16.2 lg62.1 (by norm_num) (by norm_num)
  · exact cov84 hρ hρr (by linarith) hc

theorem cov82 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43818643/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (87652907/81920000 : ℝ) with hb | hb
  · exact ival (43818643/40960000 : ℝ) (87652907/81920000 : ℝ) (125108589/40960000 : ℝ) (137/128 : ℝ) (391/128 : ℝ) (33975331/500000000 : ℝ) (2233354591/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg16.2 lg62.1 (by norm_num) (by norm_num)
  · exact cov83 hρ hρr (by linarith) hc

theorem cov81 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21901511/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43818643/40960000 : ℝ) with hb | hb
  · exact ival (21901511/20480000 : ℝ) (43818643/40960000 : ℝ) (12512421/4096000 : ℝ) (1095/1024 : ℝ) (391/128 : ℝ) (670378367/10000000000 : ℝ) (2233354591/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg15.2 lg62.1 (by norm_num) (by norm_num)
  · exact cov82 hρ hρr (by linarith) hc

theorem cov80 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43787401/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21901511/20480000 : ℝ) with hb | hb
  · exact ival (43787401/40960000 : ℝ) (21901511/20480000 : ℝ) (125139831/40960000 : ℝ) (1095/1024 : ℝ) (391/128 : ℝ) (670378367/10000000000 : ℝ) (2233354591/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg15.2 lg62.1 (by norm_num) (by norm_num)
  · exact cov81 hρ hρr (by linarith) hc

theorem cov79 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2188589/2048000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43787401/40960000 : ℝ) with hb | hb
  · exact ival (2188589/2048000 : ℝ) (43787401/40960000 : ℝ) (31288863/10240000 : ℝ) (1095/1024 : ℝ) (391/128 : ℝ) (670378367/10000000000 : ℝ) (2233354591/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg15.2 lg62.1 (by norm_num) (by norm_num)
  · exact cov80 hρ hρr (by linarith) hc

theorem cov78 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43756159/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2188589/2048000 : ℝ) with hb | hb
  · exact ival (43756159/40960000 : ℝ) (2188589/2048000 : ℝ) (125171073/40960000 : ℝ) (547/512 : ℝ) (1565/512 : ℝ) (330620887/5000000000 : ℝ) (5586582387/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg14.2 lg63.1 (by norm_num) (by norm_num)
  · exact cov79 hρ hρr (by linarith) hc

theorem cov77 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21870269/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43756159/40960000 : ℝ) with hb | hb
  · exact ival (21870269/20480000 : ℝ) (43756159/40960000 : ℝ) (62593347/20480000 : ℝ) (547/512 : ℝ) (1565/512 : ℝ) (330620887/5000000000 : ℝ) (5586582387/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg14.2 lg63.1 (by norm_num) (by norm_num)
  · exact cov78 hρ hρr (by linarith) hc

theorem cov76 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43724917/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21870269/20480000 : ℝ) with hb | hb
  · exact ival (43724917/40960000 : ℝ) (21870269/20480000 : ℝ) (25040463/8192000 : ℝ) (547/512 : ℝ) (1565/512 : ℝ) (330620887/5000000000 : ℝ) (5586582387/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg14.2 lg63.1 (by norm_num) (by norm_num)
  · exact cov77 hρ hρr (by linarith) hc

theorem cov75 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2731831/2560000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43724917/40960000 : ℝ) with hb | hb
  · exact ival (2731831/2560000 : ℝ) (43724917/40960000 : ℝ) (7826121/2560000 : ℝ) (1093/1024 : ℝ) (1565/512 : ℝ) (326048413/5000000000 : ℝ) (5586582387/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg13.2 lg63.1 (by norm_num) (by norm_num)
  · exact cov76 hρ hρr (by linarith) hc

theorem cov74 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1747747/1638400 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2731831/2560000 : ℝ) with hb | hb
  · exact ival (1747747/1638400 : ℝ) (2731831/2560000 : ℝ) (125233557/40960000 : ℝ) (1093/1024 : ℝ) (1565/512 : ℝ) (326048413/5000000000 : ℝ) (5586582387/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg13.2 lg63.1 (by norm_num) (by norm_num)
  · exact cov75 hρ hρr (by linarith) hc

theorem cov73 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21839027/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1747747/1638400 : ℝ) with hb | hb
  · exact ival (21839027/20480000 : ℝ) (1747747/1638400 : ℝ) (62624589/20480000 : ℝ) (273/256 : ℝ) (783/256 : ℝ) (160735877/2500000000 : ℝ) (1117955251/1000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg12.2 lg64.1 (by norm_num) (by norm_num)
  · exact cov74 hρ hρr (by linarith) hc

theorem cov72 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43662433/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21839027/20480000 : ℝ) with hb | hb
  · exact ival (43662433/40960000 : ℝ) (21839027/20480000 : ℝ) (125264799/40960000 : ℝ) (273/256 : ℝ) (783/256 : ℝ) (160735877/2500000000 : ℝ) (1117955251/1000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg12.2 lg64.1 (by norm_num) (by norm_num)
  · exact cov73 hρ hρr (by linarith) hc

theorem cov71 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10911703/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43662433/40960000 : ℝ) with hb | hb
  · exact ival (10911703/10240000 : ℝ) (43662433/40960000 : ℝ) (6264021/2048000 : ℝ) (273/256 : ℝ) (783/256 : ℝ) (160735877/2500000000 : ℝ) (1117955251/1000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg12.2 lg64.1 (by norm_num) (by norm_num)
  · exact cov72 hρ hρr (by linarith) hc

theorem cov70 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43631191/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10911703/10240000 : ℝ) with hb | hb
  · exact ival (43631191/40960000 : ℝ) (10911703/10240000 : ℝ) (125296041/40960000 : ℝ) (1091/1024 : ℝ) (783/256 : ℝ) (633781803/10000000000 : ℝ) (1117955251/1000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg11.2 lg64.1 (by norm_num) (by norm_num)
  · exact cov71 hρ hρr (by linarith) hc

theorem cov69 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4361557/4096000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43631191/40960000 : ℝ) with hb | hb
  · exact ival (4361557/4096000 : ℝ) (43631191/40960000 : ℝ) (62655831/20480000 : ℝ) (1091/1024 : ℝ) (783/256 : ℝ) (633781803/10000000000 : ℝ) (1117955251/1000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg11.2 lg64.1 (by norm_num) (by norm_num)
  · exact cov70 hρ hρr (by linarith) hc

theorem cov68 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43599949/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4361557/4096000 : ℝ) with hb | hb
  · exact ival (43599949/40960000 : ℝ) (4361557/4096000 : ℝ) (125327283/40960000 : ℝ) (545/512 : ℝ) (1567/512 : ℝ) (312305849/5000000000 : ℝ) (1398242021/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg10.2 lg65.1 (by norm_num) (by norm_num)
  · exact cov69 hρ hρr (by linarith) hc

theorem cov67 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5448041/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43599949/40960000 : ℝ) with hb | hb
  · exact ival (5448041/5120000 : ℝ) (43599949/40960000 : ℝ) (15667863/5120000 : ℝ) (545/512 : ℝ) (1567/512 : ℝ) (312305849/5000000000 : ℝ) (1398242021/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg10.2 lg65.1 (by norm_num) (by norm_num)
  · exact cov68 hρ hρr (by linarith) hc

theorem cov66 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43568707/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5448041/5120000 : ℝ) with hb | hb
  · exact ival (43568707/40960000 : ℝ) (5448041/5120000 : ℝ) (5014341/1638400 : ℝ) (545/512 : ℝ) (1567/512 : ℝ) (312305849/5000000000 : ℝ) (1398242021/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg10.2 lg65.1 (by norm_num) (by norm_num)
  · exact cov67 hρ hρr (by linarith) hc

theorem cov65 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21776543/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43568707/40960000 : ℝ) with hb | hb
  · exact ival (21776543/20480000 : ℝ) (43568707/40960000 : ℝ) (62687073/20480000 : ℝ) (1089/1024 : ℝ) (1567/512 : ℝ) (24617327/400000000 : ℝ) (1398242021/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg9.2 lg65.1 (by norm_num) (by norm_num)
  · exact cov66 hρ hρr (by linarith) hc

theorem cov64 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8707493/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21776543/20480000 : ℝ) with hb | hb
  · exact ival (8707493/8192000 : ℝ) (21776543/20480000 : ℝ) (125389767/40960000 : ℝ) (1089/1024 : ℝ) (1567/512 : ℝ) (24617327/400000000 : ℝ) (1398242021/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg9.2 lg65.1 (by norm_num) (by norm_num)
  · exact cov65 hρ hρr (by linarith) hc

theorem cov63 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10880461/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8707493/8192000 : ℝ) with hb | hb
  · exact ival (10880461/10240000 : ℝ) (8707493/8192000 : ℝ) (31351347/10240000 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (30312311/500000000 : ℝ) (11192315753/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg8.2 lg66.1 (by norm_num) (by norm_num)
  · exact cov64 hρ hρr (by linarith) hc

theorem cov62 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43506223/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10880461/10240000 : ℝ) with hb | hb
  · exact ival (43506223/40960000 : ℝ) (10880461/10240000 : ℝ) (125421009/40960000 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (30312311/500000000 : ℝ) (11192315753/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg8.2 lg66.1 (by norm_num) (by norm_num)
  · exact cov63 hρ hρr (by linarith) hc

theorem cov61 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21745301/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43506223/40960000 : ℝ) with hb | hb
  · exact ival (21745301/20480000 : ℝ) (43506223/40960000 : ℝ) (12543663/4096000 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (30312311/500000000 : ℝ) (11192315753/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg8.2 lg66.1 (by norm_num) (by norm_num)
  · exact cov62 hρ hρr (by linarith) hc

theorem cov60 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43474981/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21745301/20480000 : ℝ) with hb | hb
  · exact ival (43474981/40960000 : ℝ) (21745301/20480000 : ℝ) (125452251/40960000 : ℝ) (1087/1024 : ℝ) (49/16 : ℝ) (597050817/10000000000 : ℝ) (11192315753/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg66.1 (by norm_num) (by norm_num)
  · exact cov61 hρ hρr (by linarith) hc

theorem cov59 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (271621/256000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43474981/40960000 : ℝ) with hb | hb
  · exact ival (271621/256000 : ℝ) (43474981/40960000 : ℝ) (3920871/1280000 : ℝ) (1087/1024 : ℝ) (49/16 : ℝ) (597050817/10000000000 : ℝ) (11192315753/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg66.1 (by norm_num) (by norm_num)
  · exact cov60 hρ hρr (by linarith) hc

theorem cov58 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43443739/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (271621/256000 : ℝ) with hb | hb
  · exact ival (43443739/40960000 : ℝ) (271621/256000 : ℝ) (125483493/40960000 : ℝ) (543/512 : ℝ) (1569/512 : ℝ) (11756939/200000000 : ℝ) (1399836409/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg67.1 (by norm_num) (by norm_num)
  · exact cov59 hρ hρr (by linarith) hc

theorem cov57 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21714059/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43443739/40960000 : ℝ) with hb | hb
  · exact ival (21714059/20480000 : ℝ) (43443739/40960000 : ℝ) (62749557/20480000 : ℝ) (543/512 : ℝ) (1569/512 : ℝ) (11756939/200000000 : ℝ) (1399836409/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg67.1 (by norm_num) (by norm_num)
  · exact cov58 hρ hρr (by linarith) hc

theorem cov56 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43412497/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21714059/20480000 : ℝ) with hb | hb
  · exact ival (43412497/40960000 : ℝ) (21714059/20480000 : ℝ) (25102947/8192000 : ℝ) (543/512 : ℝ) (1569/512 : ℝ) (11756939/200000000 : ℝ) (1399836409/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg67.1 (by norm_num) (by norm_num)
  · exact cov57 hρ hρr (by linarith) hc

theorem cov55 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10849219/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43412497/40960000 : ℝ) with hb | hb
  · exact ival (10849219/10240000 : ℝ) (43412497/40960000 : ℝ) (31382589/10240000 : ℝ) (1085/1024 : ℝ) (1569/512 : ℝ) (115726921/2000000000 : ℝ) (1399836409/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg67.1 (by norm_num) (by norm_num)
  · exact cov56 hρ hρr (by linarith) hc

theorem cov54 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8676251/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10849219/10240000 : ℝ) with hb | hb
  · exact ival (8676251/8192000 : ℝ) (10849219/10240000 : ℝ) (125545977/40960000 : ℝ) (1085/1024 : ℝ) (1569/512 : ℝ) (115726921/2000000000 : ℝ) (1399836409/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg67.1 (by norm_num) (by norm_num)
  · exact cov55 hρ hρr (by linarith) hc

theorem cov53 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21682817/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8676251/8192000 : ℝ) with hb | hb
  · exact ival (21682817/20480000 : ℝ) (8676251/8192000 : ℝ) (62780799/20480000 : ℝ) (1085/1024 : ℝ) (785/256 : ℝ) (115726921/2000000000 : ℝ) (1400632841/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg68.1 (by norm_num) (by norm_num)
  · exact cov54 hρ hρr (by linarith) hc

theorem cov52 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43350013/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21682817/20480000 : ℝ) with hb | hb
  · exact ival (43350013/40960000 : ℝ) (21682817/20480000 : ℝ) (125577219/40960000 : ℝ) (271/256 : ℝ) (785/256 : ℝ) (113882753/2000000000 : ℝ) (1400632841/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg68.1 (by norm_num) (by norm_num)
  · exact cov53 hρ hρr (by linarith) hc

theorem cov51 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5416799/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43350013/40960000 : ℝ) with hb | hb
  · exact ival (5416799/5120000 : ℝ) (43350013/40960000 : ℝ) (3139821/1024000 : ℝ) (271/256 : ℝ) (785/256 : ℝ) (113882753/2000000000 : ℝ) (1400632841/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg68.1 (by norm_num) (by norm_num)
  · exact cov52 hρ hρr (by linarith) hc

theorem cov50 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43318771/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5416799/5120000 : ℝ) with hb | hb
  · exact ival (43318771/40960000 : ℝ) (5416799/5120000 : ℝ) (125608461/40960000 : ℝ) (271/256 : ℝ) (785/256 : ℝ) (113882753/2000000000 : ℝ) (1400632841/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg68.1 (by norm_num) (by norm_num)
  · exact cov51 hρ hρr (by linarith) hc

theorem cov49 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (866063/819200 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43318771/40960000 : ℝ) with hb | hb
  · exact ival (866063/819200 : ℝ) (43318771/40960000 : ℝ) (62812041/20480000 : ℝ) (271/256 : ℝ) (785/256 : ℝ) (113882753/2000000000 : ℝ) (1400632841/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg68.1 (by norm_num) (by norm_num)
  · exact cov50 hρ hρr (by linarith) hc

theorem cov48 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (43287529/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (866063/819200 : ℝ) with hb | hb
  · exact ival (43287529/40960000 : ℝ) (866063/819200 : ℝ) (125639703/40960000 : ℝ) (271/256 : ℝ) (785/256 : ℝ) (113882753/2000000000 : ℝ) (1400632841/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg68.1 (by norm_num) (by norm_num)
  · exact cov49 hρ hρr (by linarith) hc

theorem cov47 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10817977/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (43287529/40960000 : ℝ) with hb | hb
  · exact ival (10817977/10240000 : ℝ) (43287529/40960000 : ℝ) (31413831/10240000 : ℝ) (271/256 : ℝ) (1571/512 : ℝ) (113882753/2000000000 : ℝ) (11211430127/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg69.1 (by norm_num) (by norm_num)
  · exact cov48 hρ hρr (by linarith) hc

theorem cov46 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21620333/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10817977/10240000 : ℝ) with hb | hb
  · exact ival (21620333/20480000 : ℝ) (10817977/10240000 : ℝ) (62843283/20480000 : ℝ) (271/256 : ℝ) (1571/512 : ℝ) (113882753/2000000000 : ℝ) (11211430127/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg69.1 (by norm_num) (by norm_num)
  · exact cov47 hρ hρr (by linarith) hc

theorem cov45 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2700589/2560000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21620333/20480000 : ℝ) with hb | hb
  · exact ival (2700589/2560000 : ℝ) (21620333/20480000 : ℝ) (7857363/2560000 : ℝ) (271/256 : ℝ) (1571/512 : ℝ) (113882753/2000000000 : ℝ) (11211430127/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg69.1 (by norm_num) (by norm_num)
  · exact cov46 hρ hρr (by linarith) hc

theorem cov44 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21589091/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2700589/2560000 : ℝ) with hb | hb
  · exact ival (21589091/20480000 : ℝ) (2700589/2560000 : ℝ) (2514981/819200 : ℝ) (271/256 : ℝ) (393/128 : ℝ) (113882753/2000000000 : ℝ) (5608896737/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg70.1 (by norm_num) (by norm_num)
  · exact cov45 hρ hρr (by linarith) hc

theorem cov43 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2157347/2048000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21589091/20480000 : ℝ) with hb | hb
  · exact ival (2157347/2048000 : ℝ) (21589091/20480000 : ℝ) (31445073/10240000 : ℝ) (271/256 : ℝ) (393/128 : ℝ) (113882753/2000000000 : ℝ) (5608896737/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg70.1 (by norm_num) (by norm_num)
  · exact cov44 hρ hρr (by linarith) hc

theorem cov42 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21557849/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2157347/2048000 : ℝ) with hb | hb
  · exact ival (21557849/20480000 : ℝ) (2157347/2048000 : ℝ) (62905767/20480000 : ℝ) (271/256 : ℝ) (1573/512 : ℝ) (113882753/2000000000 : ℝ) (448966111/400000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg71.1 (by norm_num) (by norm_num)
  · exact cov43 hρ hρr (by linarith) hc

theorem cov41 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5385557/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21557849/20480000 : ℝ) with hb | hb
  · exact ival (5385557/5120000 : ℝ) (21557849/20480000 : ℝ) (15730347/5120000 : ℝ) (67/64 : ℝ) (1573/512 : ℝ) (458095361/10000000000 : ℝ) (448966111/400000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg71.1 (by norm_num) (by norm_num)
  · exact cov42 hρ hρr (by linarith) hc

theorem cov40 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21526607/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5385557/5120000 : ℝ) with hb | hb
  · exact ival (21526607/20480000 : ℝ) (5385557/5120000 : ℝ) (62937009/20480000 : ℝ) (67/64 : ℝ) (1573/512 : ℝ) (458095361/10000000000 : ℝ) (448966111/400000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg71.1 (by norm_num) (by norm_num)
  · exact cov41 hρ hρr (by linarith) hc

theorem cov39 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10755493/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21526607/20480000 : ℝ) with hb | hb
  · exact ival (10755493/10240000 : ℝ) (21526607/20480000 : ℝ) (6295263/2048000 : ℝ) (67/64 : ℝ) (787/256 : ℝ) (458095361/10000000000 : ℝ) (5615254017/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg72.1 (by norm_num) (by norm_num)
  · exact cov40 hρ hρr (by linarith) hc

theorem cov38 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4299073/4096000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10755493/10240000 : ℝ) with hb | hb
  · exact ival (4299073/4096000 : ℝ) (10755493/10240000 : ℝ) (62968251/20480000 : ℝ) (67/64 : ℝ) (787/256 : ℝ) (458095361/10000000000 : ℝ) (5615254017/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg72.1 (by norm_num) (by norm_num)
  · exact cov39 hρ hρr (by linarith) hc

theorem cov37 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (335621/320000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4299073/4096000 : ℝ) with hb | hb
  · exact ival (335621/320000 : ℝ) (4299073/4096000 : ℝ) (984123/320000 : ℝ) (67/64 : ℝ) (1575/512 : ℝ) (458095361/10000000000 : ℝ) (11236859257/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg73.1 (by norm_num) (by norm_num)
  · exact cov38 hρ hρr (by linarith) hc

theorem cov36 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21464123/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (335621/320000 : ℝ) with hb | hb
  · exact ival (21464123/20480000 : ℝ) (335621/320000 : ℝ) (62999493/20480000 : ℝ) (67/64 : ℝ) (1575/512 : ℝ) (458095361/10000000000 : ℝ) (11236859257/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg73.1 (by norm_num) (by norm_num)
  · exact cov37 hρ hρr (by linarith) hc

theorem cov35 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10724251/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21464123/20480000 : ℝ) with hb | hb
  · exact ival (10724251/10240000 : ℝ) (21464123/20480000 : ℝ) (31507557/10240000 : ℝ) (67/64 : ℝ) (1575/512 : ℝ) (458095361/10000000000 : ℝ) (11236859257/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg73.1 (by norm_num) (by norm_num)
  · exact cov36 hρ hρr (by linarith) hc

theorem cov34 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21432881/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10724251/10240000 : ℝ) with hb | hb
  · exact ival (21432881/20480000 : ℝ) (10724251/10240000 : ℝ) (12606147/4096000 : ℝ) (67/64 : ℝ) (197/64 : ℝ) (458095361/10000000000 : ℝ) (702700403/625000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg74.1 (by norm_num) (by norm_num)
  · exact cov35 hρ hρr (by linarith) hc

theorem cov33 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1070863/1024000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21432881/20480000 : ℝ) with hb | hb
  · exact ival (1070863/1024000 : ℝ) (21432881/20480000 : ℝ) (15761589/5120000 : ℝ) (67/64 : ℝ) (197/64 : ℝ) (458095361/10000000000 : ℝ) (702700403/625000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg74.1 (by norm_num) (by norm_num)
  · exact cov34 hρ hρr (by linarith) hc

theorem cov32 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21401639/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1070863/1024000 : ℝ) with hb | hb
  · exact ival (21401639/20480000 : ℝ) (1070863/1024000 : ℝ) (63061977/20480000 : ℝ) (67/64 : ℝ) (1577/512 : ℝ) (458095361/10000000000 : ℝ) (5624774807/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg75.1 (by norm_num) (by norm_num)
  · exact cov33 hρ hρr (by linarith) hc

theorem cov31 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10693009/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21401639/20480000 : ℝ) with hb | hb
  · exact ival (10693009/10240000 : ℝ) (21401639/20480000 : ℝ) (31538799/10240000 : ℝ) (67/64 : ℝ) (1577/512 : ℝ) (458095361/10000000000 : ℝ) (5624774807/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg75.1 (by norm_num) (by norm_num)
  · exact cov32 hρ hρr (by linarith) hc

theorem cov30 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21370397/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10693009/10240000 : ℝ) with hb | hb
  · exact ival (21370397/20480000 : ℝ) (10693009/10240000 : ℝ) (63093219/20480000 : ℝ) (67/64 : ℝ) (1577/512 : ℝ) (458095361/10000000000 : ℝ) (5624774807/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg75.1 (by norm_num) (by norm_num)
  · exact cov31 hρ hρr (by linarith) hc

theorem cov29 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2669347/2560000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21370397/20480000 : ℝ) with hb | hb
  · exact ival (2669347/2560000 : ℝ) (21370397/20480000 : ℝ) (1577721/512000 : ℝ) (67/64 : ℝ) (789/256 : ℝ) (458095361/10000000000 : ℝ) (5627944379/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg76.1 (by norm_num) (by norm_num)
  · exact cov30 hρ hρr (by linarith) hc

theorem cov28 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4267831/4096000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2669347/2560000 : ℝ) with hb | hb
  · exact ival (4267831/4096000 : ℝ) (2669347/2560000 : ℝ) (63124461/20480000 : ℝ) (67/64 : ℝ) (789/256 : ℝ) (458095361/10000000000 : ℝ) (5627944379/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg76.1 (by norm_num) (by norm_num)
  · exact cov29 hρ hρr (by linarith) hc

theorem cov27 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10661767/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4267831/4096000 : ℝ) with hb | hb
  · exact ival (10661767/10240000 : ℝ) (4267831/4096000 : ℝ) (31570041/10240000 : ℝ) (67/64 : ℝ) (1579/512 : ℝ) (458095361/10000000000 : ℝ) (5631111943/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg77.1 (by norm_num) (by norm_num)
  · exact cov28 hρ hρr (by linarith) hc

theorem cov26 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21307913/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10661767/10240000 : ℝ) with hb | hb
  · exact ival (21307913/20480000 : ℝ) (10661767/10240000 : ℝ) (63155703/20480000 : ℝ) (67/64 : ℝ) (1579/512 : ℝ) (458095361/10000000000 : ℝ) (5631111943/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg77.1 (by norm_num) (by norm_num)
  · exact cov27 hρ hρr (by linarith) hc

theorem cov25 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5323073/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21307913/20480000 : ℝ) with hb | hb
  · exact ival (5323073/5120000 : ℝ) (21307913/20480000 : ℝ) (15792831/5120000 : ℝ) (67/64 : ℝ) (1579/512 : ℝ) (458095361/10000000000 : ℝ) (5631111943/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg77.1 (by norm_num) (by norm_num)
  · exact cov26 hρ hρr (by linarith) hc

theorem cov24 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21276671/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5323073/5120000 : ℝ) with hb | hb
  · exact ival (21276671/20480000 : ℝ) (5323073/5120000 : ℝ) (12637389/4096000 : ℝ) (67/64 : ℝ) (395/128 : ℝ) (458095361/10000000000 : ℝ) (2817138751/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg78.1 (by norm_num) (by norm_num)
  · exact cov25 hρ hρr (by linarith) hc

theorem cov23 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (425221/409600 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21276671/20480000 : ℝ) with hb | hb
  · exact ival (425221/409600 : ℝ) (21276671/20480000 : ℝ) (31601283/10240000 : ℝ) (33/32 : ℝ) (395/128 : ℝ) (307716587/10000000000 : ℝ) (2817138751/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg78.1 (by norm_num) (by norm_num)
  · exact cov24 hρ hρr (by linarith) hc

theorem cov22 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (21245429/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (425221/409600 : ℝ) with hb | hb
  · exact ival (21245429/20480000 : ℝ) (425221/409600 : ℝ) (63218187/20480000 : ℝ) (33/32 : ℝ) (395/128 : ℝ) (307716587/10000000000 : ℝ) (2817138751/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg78.1 (by norm_num) (by norm_num)
  · exact cov23 hρ hρr (by linarith) hc

theorem cov21 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1326863/1280000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (21245429/20480000 : ℝ) with hb | hb
  · exact ival (1326863/1280000 : ℝ) (21245429/20480000 : ℝ) (3952113/1280000 : ℝ) (33/32 : ℝ) (1581/512 : ℝ) (307716587/10000000000 : ℝ) (2818720529/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg79.1 (by norm_num) (by norm_num)
  · exact cov22 hρ hρr (by linarith) hc

theorem cov20 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10599283/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1326863/1280000 : ℝ) with hb | hb
  · exact ival (10599283/10240000 : ℝ) (1326863/1280000 : ℝ) (1265301/409600 : ℝ) (33/32 : ℝ) (791/256 : ℝ) (307716587/10000000000 : ℝ) (11281205227/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg80.1 (by norm_num) (by norm_num)
  · exact cov21 hρ hρr (by linarith) hc

theorem cov19 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5291831/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10599283/10240000 : ℝ) with hb | hb
  · exact ival (5291831/5120000 : ℝ) (10599283/10240000 : ℝ) (15824073/5120000 : ℝ) (33/32 : ℝ) (791/256 : ℝ) (307716587/10000000000 : ℝ) (11281205227/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg80.1 (by norm_num) (by norm_num)
  · exact cov20 hρ hρr (by linarith) hc

theorem cov18 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10568041/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5291831/5120000 : ℝ) with hb | hb
  · exact ival (10568041/10240000 : ℝ) (5291831/5120000 : ℝ) (31663767/10240000 : ℝ) (33/32 : ℝ) (1583/512 : ℝ) (307716587/10000000000 : ℝ) (5643762171/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg81.1 (by norm_num) (by norm_num)
  · exact cov19 hρ hρr (by linarith) hc

theorem cov17 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (527621/512000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10568041/10240000 : ℝ) with hb | hb
  · exact ival (527621/512000 : ℝ) (10568041/10240000 : ℝ) (7919847/2560000 : ℝ) (33/32 : ℝ) (99/32 : ℝ) (307716587/10000000000 : ℝ) (11293839467/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg82.1 (by norm_num) (by norm_num)
  · exact cov18 hρ hρr (by linarith) hc

theorem cov16 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10536799/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (527621/512000 : ℝ) with hb | hb
  · exact ival (10536799/10240000 : ℝ) (527621/512000 : ℝ) (31695009/10240000 : ℝ) (33/32 : ℝ) (1585/512 : ℝ) (307716587/10000000000 : ℝ) (11300150607/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg83.1 (by norm_num) (by norm_num)
  · exact cov17 hρ hρr (by linarith) hc

theorem cov15 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5260589/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10536799/10240000 : ℝ) with hb | hb
  · exact ival (5260589/5120000 : ℝ) (10536799/10240000 : ℝ) (3171063/1024000 : ℝ) (33/32 : ℝ) (793/256 : ℝ) (307716587/10000000000 : ℝ) (2261291553/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg84.1 (by norm_num) (by norm_num)
  · exact cov16 hρ hρr (by linarith) hc

theorem cov14 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10505557/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5260589/5120000 : ℝ) with hb | hb
  · exact ival (10505557/10240000 : ℝ) (5260589/5120000 : ℝ) (31726251/10240000 : ℝ) (33/32 : ℝ) (793/256 : ℝ) (307716587/10000000000 : ℝ) (2261291553/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg84.1 (by norm_num) (by norm_num)
  · exact cov15 hρ hρr (by linarith) hc

theorem cov13 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (655621/640000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10505557/10240000 : ℝ) with hb | hb
  · exact ival (655621/640000 : ℝ) (10505557/10240000 : ℝ) (1983867/640000 : ℝ) (33/32 : ℝ) (1587/512 : ℝ) (307716587/10000000000 : ℝ) (11312760949/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg85.1 (by norm_num) (by norm_num)
  · exact cov14 hρ hρr (by linarith) hc

theorem cov12 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2094863/2048000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (655621/640000 : ℝ) with hb | hb
  · exact ival (2094863/2048000 : ℝ) (655621/640000 : ℝ) (31757493/10240000 : ℝ) (33/32 : ℝ) (397/128 : ℝ) (307716587/10000000000 : ℝ) (11319060161/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg86.1 (by norm_num) (by norm_num)
  · exact cov13 hρ hρr (by linarith) hc

theorem cov11 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5229347/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2094863/2048000 : ℝ) with hb | hb
  · exact ival (5229347/5120000 : ℝ) (2094863/2048000 : ℝ) (15886557/5120000 : ℝ) (65/64 : ℝ) (1589/512 : ℝ) (77520933/5000000000 : ℝ) (1132535541/1000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg87.1 (by norm_num) (by norm_num)
  · exact cov12 hρ hρr (by linarith) hc

theorem cov10 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10443073/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5229347/5120000 : ℝ) with hb | hb
  · exact ival (10443073/10240000 : ℝ) (5229347/5120000 : ℝ) (6357747/2048000 : ℝ) (65/64 : ℝ) (1589/512 : ℝ) (77520933/5000000000 : ℝ) (1132535541/1000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg87.1 (by norm_num) (by norm_num)
  · exact cov11 hρ hρr (by linarith) hc

theorem cov9 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2606863/2560000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10443073/10240000 : ℝ) with hb | hb
  · exact ival (2606863/2560000 : ℝ) (10443073/10240000 : ℝ) (7951089/2560000 : ℝ) (65/64 : ℝ) (795/256 : ℝ) (77520933/5000000000 : ℝ) (11331646697/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg88.1 (by norm_num) (by norm_num)
  · exact cov10 hρ hρr (by linarith) hc

theorem cov8 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10411831/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2606863/2560000 : ℝ) with hb | hb
  · exact ival (10411831/10240000 : ℝ) (2606863/2560000 : ℝ) (31819977/10240000 : ℝ) (65/64 : ℝ) (1591/512 : ℝ) (77520933/5000000000 : ℝ) (2834483507/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg89.1 (by norm_num) (by norm_num)
  · exact cov9 hρ hρr (by linarith) hc

theorem cov7 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1039621/1024000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10411831/10240000 : ℝ) with hb | hb
  · exact ival (1039621/1024000 : ℝ) (10411831/10240000 : ℝ) (15917799/5120000 : ℝ) (65/64 : ℝ) (199/64 : ℝ) (77520933/5000000000 : ℝ) (11344217409/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg90.1 (by norm_num) (by norm_num)
  · exact cov8 hρ hρr (by linarith) hc

theorem cov6 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10380589/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1039621/1024000 : ℝ) with hb | hb
  · exact ival (10380589/10240000 : ℝ) (1039621/1024000 : ℝ) (31851219/10240000 : ℝ) (65/64 : ℝ) (1593/512 : ℝ) (77520933/5000000000 : ℝ) (2837624211/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg91.1 (by norm_num) (by norm_num)
  · exact cov7 hρ hρr (by linarith) hc

theorem cov5 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1295621/1280000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10380589/10240000 : ℝ) with hb | hb
  · exact ival (1295621/1280000 : ℝ) (10380589/10240000 : ℝ) (796671/256000 : ℝ) (65/64 : ℝ) (1593/512 : ℝ) (77520933/5000000000 : ℝ) (2837624211/2500000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg91.1 (by norm_num) (by norm_num)
  · exact cov6 hρ hρr (by linarith) hc

theorem cov4 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10349347/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1295621/1280000 : ℝ) with hb | hb
  · exact ival (10349347/10240000 : ℝ) (1295621/1280000 : ℝ) (31882461/10240000 : ℝ) (65/64 : ℝ) (797/256 : ℝ) (77520933/5000000000 : ℝ) (5678386169/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg92.1 (by norm_num) (by norm_num)
  · exact cov5 hρ hρr (by linarith) hc

theorem cov3 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5166863/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10349347/10240000 : ℝ) with hb | hb
  · exact ival (5166863/5120000 : ℝ) (10349347/10240000 : ℝ) (15949041/5120000 : ℝ) (65/64 : ℝ) (1595/512 : ℝ) (77520933/5000000000 : ℝ) (11363043897/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg93.1 (by norm_num) (by norm_num)
  · exact cov4 hρ hρr (by linarith) hc

theorem cov2 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2575621/2560000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5166863/5120000 : ℝ) with hb | hb
  · exact ival (2575621/2560000 : ℝ) (5166863/5120000 : ℝ) (7982331/2560000 : ℝ) (65/64 : ℝ) (399/128 : ℝ) (77520933/5000000000 : ℝ) (454772461/400000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg94.1 (by norm_num) (by norm_num)
  · exact cov3 hρ hρr (by linarith) hc

theorem cov1 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5135621/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2575621/2560000 : ℝ) with hb | hb
  · exact ival (5135621/5120000 : ℝ) (2575621/2560000 : ℝ) (15980283/5120000 : ℝ) (1 : ℝ) (799/256 : ℝ) (0 : ℝ) (44460293/39062500 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg95.1 (by norm_num) (by norm_num)
  · exact cov2 hρ hρr (by linarith) hc

theorem cov0 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1 : ℝ) ≤ ρ) (hc : ρ ≤ (576602729/524288000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5135621/5120000 : ℝ) with hb | hb
  · exact ival (1 : ℝ) (5135621/5120000 : ℝ) (15621/5000 : ℝ) (1 : ℝ) (25/8 : ℝ) (0 : ℝ) (11394342827/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg96.1 (by norm_num) (by norm_num)
  · exact cov1 hρ hρr (by linarith) hc

end L41

open L41

theorem solution : ∀ ρ r : ℝ, 1 < ρ → ρ < r → (1 : ℝ) ≤ ρ → ρ ≤ (576602729/524288000 : ℝ) →
    (4.1242 : ℝ) ≤ ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by
  intro ρ r hρ hρr ha hb
  have := cov0 hρ hρr ha hb
  have e : (4.1242 : ℝ) = 20621 / 5000 := by norm_num
  rw [e]; exact this
