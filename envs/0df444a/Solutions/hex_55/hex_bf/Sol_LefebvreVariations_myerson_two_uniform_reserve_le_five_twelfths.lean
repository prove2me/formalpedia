-- Prove2me | solution 1 for LefebvreVariations.myerson_two_uniform_reserve_le_five_twelfths
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:07:20.992862+00:00
-- url     : https://prove2.me/submissions/032d3473-9516-45c1-97c8-07649cac557d

import Mathlib

open MeasureTheory Set

namespace MyeW

/-- the integrand -/
noncomputable def F (r x y : ℝ) : ℝ :=
  if r ≤ max x y then (if r ≤ min x y then min x y else r) else 0

lemma int_eq_of_Ioo (f g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (h : ∀ y ∈ Ioo a b, f y = g y) :
    ∫ y in a..b, f y = ∫ y in a..b, g y := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

lemma F_meas (r x : ℝ) : Measurable (fun y => F r x y) := by
  unfold F
  refine Measurable.ite (measurableSet_le measurable_const (by fun_prop)) ?_ measurable_const
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const

lemma F_bound (r x y : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hx : x ≤ 1) : ‖F r x y‖ ≤ max 1 |y| := by
  unfold F
  split_ifs with h1 h2
  · rw [Real.norm_eq_abs]
    have : min x y ≤ 1 := (min_le_left _ _).trans hx
    have h0 : 0 ≤ min x y := le_trans hr h2
    rw [abs_of_nonneg h0]; exact le_max_of_le_left this
  · rw [Real.norm_eq_abs, abs_of_nonneg hr]; exact le_max_of_le_left hr1
  · simp

lemma F_ii (r x : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hx : x ≤ 1) (a b : ℝ) :
    IntervalIntegrable (fun y => F r x y) volume a b := by
  have hc : IntervalIntegrable (fun y => max 1 |y|) volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  refine hc.mono_fun (F_meas r x).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  rw [Real.norm_eq_abs (max 1 |y|), abs_of_nonneg (le_max_of_le_left zero_le_one)]
  exact F_bound r x y hr hr1 hx

lemma inner_lt (r x : ℝ) (hr1 : r ≤ 1) (hx0 : 0 ≤ x) (hxr : x < r) :
    ∫ y in (0:ℝ)..1, F r x y = r * (1 - r) := by
  have hr : 0 ≤ r := le_trans hx0 hxr.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (F_ii r x hr hr1 (by linarith) 0 r)
    (F_ii r x hr hr1 (by linarith) r 1)]
  have h1 : ∫ y in (0:ℝ)..r, F r x y = ∫ y in (0:ℝ)..r, (0:ℝ) := by
    apply int_eq_of_Ioo _ _ 0 r hr
    intro y hy
    unfold F
    rw [if_neg]
    rw [not_le, max_lt_iff]; exact ⟨hxr, hy.2⟩
  have h2 : ∫ y in r..1, F r x y = ∫ y in r..1, r := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hr1] at hy
    unfold F
    rw [if_pos (le_max_of_le_right hy.1), if_neg]
    rw [not_le, min_lt_iff]; left; exact hxr
  rw [h1, h2]
  simp; ring

lemma inner_ge (r x : ℝ) (hr : 0 ≤ r) (hx1 : x ≤ 1) (hxr : r ≤ x) :
    ∫ y in (0:ℝ)..1, F r x y = r ^ 2 / 2 + x - x ^ 2 / 2 := by
  have hr1 : r ≤ 1 := hxr.trans hx1
  rw [← intervalIntegral.integral_add_adjacent_intervals (F_ii r x hr hr1 hx1 0 r)
    (F_ii r x hr hr1 hx1 r 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (F_ii r x hr hr1 hx1 r x)
    (F_ii r x hr hr1 hx1 x 1)]
  have h1 : ∫ y in (0:ℝ)..r, F r x y = ∫ y in (0:ℝ)..r, r := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hr] at hy
    unfold F
    rw [if_pos (le_max_of_le_left hxr)]
    split_ifs with h
    · have : min x y = y := min_eq_right (hy.2.trans hxr)
      rw [this] at h ⊢; linarith [hy.2]
    · rfl
  have h2 : ∫ y in r..x, F r x y = ∫ y in r..x, y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hxr] at hy
    unfold F
    have : min x y = y := min_eq_right hy.2
    rw [if_pos (le_max_of_le_left hxr), this, if_pos hy.1]
  have h3 : ∫ y in x..1, F r x y = ∫ y in x..1, x := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx1] at hy
    unfold F
    have : min x y = x := min_eq_left hy.1
    rw [if_pos (le_max_of_le_left hxr), this, if_pos hxr]
  rw [h1, h2, h3]
  simp [integral_id]; ring

noncomputable def H (r x : ℝ) : ℝ := if x < r then r * (1 - r) else r ^ 2 / 2 + x - x ^ 2 / 2

lemma H_ii (r : ℝ) (a b : ℝ) : IntervalIntegrable (fun x => H r x) volume a b := by
  have hm : Measurable (fun x => H r x) := by
    unfold H
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const (by fun_prop)
  have hc : IntervalIntegrable (fun x => |r * (1 - r)| + |r ^ 2 / 2 + x - x ^ 2 / 2|) volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  refine hc.mono_fun hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  show ‖H r x‖ ≤ ‖|r * (1 - r)| + |r ^ 2 / 2 + x - x ^ 2 / 2|‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ |r * (1 - r)| + |r ^ 2 / 2 + x - x ^ 2 / 2| from
    add_nonneg (abs_nonneg _) (abs_nonneg _))]
  unfold H
  split_ifs <;> linarith [abs_nonneg (r * (1 - r)), abs_nonneg (r ^ 2 / 2 + x - x ^ 2 / 2)]

lemma revenue (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, F r x y = 1 / 3 + r ^ 2 - 4 / 3 * r ^ 3 := by
  have hcongr : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, F r x y = ∫ x in (0:ℝ)..1, H r x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [H]
    split_ifs with h
    · exact inner_lt r x hr1 hx.1 h
    · exact inner_ge r x hr hx.2 (not_lt.mp h)
  rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (H_ii r 0 r) (H_ii r r 1)]
  have h1 : ∫ x in (0:ℝ)..r, H r x = ∫ x in (0:ℝ)..r, r * (1 - r) := by
    apply int_eq_of_Ioo _ _ 0 r hr
    intro x hx; simp only [H, if_pos hx.2]
  have h2 : ∫ x in r..1, H r x = ∫ x in r..1, (r ^ 2 / 2 + x - x ^ 2 / 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr1] at hx
    simp only [H, if_neg (not_lt.mpr hx.1)]
  rw [h1, h2]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add]
  · simp [integral_id, integral_pow]; ring
  all_goals first
    | exact intervalIntegrable_const
    | (apply Continuous.intervalIntegrable; fun_prop)

end MyeW

open MyeW in
theorem solution :
    (∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (if r ≤ max x y then (if r ≤ min x y then min x y else r) else 0) ≤ 5 / 12) ∧
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (if (1 / 2 : ℝ) ≤ max x y then (if (1 / 2 : ℝ) ≤ min x y then min x y else 1 / 2) else 0)
      = 5 / 12 := by
  refine ⟨fun r hr => ?_, ?_⟩
  · have := revenue r hr.1 hr.2
    simp only [F] at this
    rw [this]
    nlinarith [sq_nonneg (r - 1 / 2), hr.1]
  · have := revenue (1 / 2) (by norm_num) (by norm_num)
    simp only [F] at this
    rw [this]; norm_num
