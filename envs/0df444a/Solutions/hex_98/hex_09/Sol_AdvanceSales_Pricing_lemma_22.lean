-- Prove2me | solution 1 for AdvanceSales.Pricing.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:51.123596+00:00
-- url     : https://prove2.me/submissions/de2237ce-fcde-45a8-a8ef-780a0d84a184

import Mathlib
import Definitions.hex_9b.hex_2c.Def_AdvanceSales_Pricing_Setting

open AdvanceSales.Pricing

private lemma cutoff_eq {k : ℝ} (hk : 0 < k) :
    (k + 1) * (1 - Real.exp (-(Wk k + k + 1))) = Wk k + k + 1 := by
  have hex : ∃ w : ℝ, -1 ≤ w ∧ w * Real.exp w = -(k + 1) * Real.exp (-(k + 1)) := by
    have hc : Continuous (fun w : ℝ => w * Real.exp w) := continuous_id.mul Real.continuous_exp
    have hm : -(k + 1) * Real.exp (-(k + 1)) ∈
        Set.Icc (-1 * Real.exp (-1)) (0 * Real.exp 0) := by
      constructor
      · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp k)
          (Real.exp_pos (-(k + 1))).le
        rw [← Real.exp_add, show k + -(k + 1) = -1 by ring] at h
        simpa only [neg_mul, one_mul, neg_le_neg_iff] using h
      · rw [zero_mul, neg_mul]
        exact neg_nonpos.mpr (by positivity)
    obtain ⟨w, hw, he⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hc.continuousOn hm
    exact ⟨w, hw.1, he⟩
  have hw : Wk k * Real.exp (Wk k) = -(k + 1) * Real.exp (-(k + 1)) := by
    unfold Wk lambertW
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).2
  have he : -(k + 1) * Real.exp (-(Wk k + k + 1)) = Wk k := by
    apply mul_right_cancel₀ (Real.exp_pos (Wk k)).ne'
    rw [mul_assoc, ← Real.exp_add, show -(Wk k + k + 1) + Wk k = -(k + 1) by ring, hw]
  linear_combination he

theorem solution (v k : ℝ) (hk : 0 < k) (hv : 1 < v)
    (hupper : v ≤ Real.exp (Wk k + k + 1)) :
    v - k - 1 ≤ p2 v ∧ p2 v ≤ v - 1 := by
  have hv0 : 0 < v := zero_lt_one.trans hv
  have hd : 0 < 1 - v⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hv)
  unfold p2
  rw [one_div]
  constructor
  · rw [show v - k - 1 = v - (k + 1) by ring, sub_le_sub_iff_left, div_le_iff₀ hd]
    let t := Wk k + k + 1
    have hlog : Real.log v ≤ t := (Real.log_le_iff_le_exp hv0).mpr hupper
    have ht : 0 < t := (Real.log_pos hv).trans_le hlog
    let a := Real.log v / t
    have ha : a * t = Real.log v := div_mul_cancel₀ _ ht.ne'
    have ha0 : 0 ≤ a := div_nonneg (Real.log_pos hv).le ht.le
    have ha1 : a ≤ 1 := (div_le_one ht).mpr hlog
    have h := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ 0)
      ha0 (sub_nonneg.mpr ha1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, mul_neg, ha, Real.exp_zero, mul_one] at h
    rw [Real.exp_neg, Real.exp_log hv0] at h
    calc
      Real.log v = a * t := ha.symm
      _ = a * ((k + 1) * (1 - Real.exp (-t))) := by rw [show (k + 1) * (1 - Real.exp (-t)) = t from cutoff_eq hk]
      _ = (k + 1) * (1 - (a * Real.exp (-t) + (1 - a))) := by ring
      _ ≤ (k + 1) * (1 - v⁻¹) := mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by positivity)
  · rw [sub_le_sub_iff_left, le_div_iff₀ hd, one_mul]
    exact Real.one_sub_inv_le_log_of_pos hv0
