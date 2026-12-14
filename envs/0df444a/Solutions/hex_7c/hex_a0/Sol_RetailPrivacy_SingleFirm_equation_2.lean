-- Prove2me | solution 1 for RetailPrivacy.SingleFirm.equation_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:45.215006+00:00
-- url     : https://prove2.me/submissions/ee5bc725-0160-4139-a5c9-7170a85444e9

import Mathlib
import Definitions.hex_45.hex_cc.Def_RetailPrivacy_SingleFirm_Model

open RetailPrivacy.SingleFirm

private lemma best_response {c δ s r : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hs : 0 ≤ s) :
    IsMaxOn (fun x => dataProfit c δ s x) (Set.Ici 0) r ↔ 2 * c * r = δ * s := by
  let m := δ * s / (2 * c)
  have hc' : 0 < 2 * c := by positivity
  have hm : 2 * c * m = δ * s := mul_div_cancel₀ _ hc'.ne'
  have gap (x : ℝ) : dataProfit c δ s m - dataProfit c δ s x = c * (x - m) ^ 2 := by
    unfold dataProfit
    linear_combination (x - m) * hm
  rw [isMaxOn_iff]
  constructor
  · intro h
    have hm0 : 0 ≤ m := div_nonneg (mul_nonneg hδ.le hs) hc'.le
    have hle := sub_nonpos.mpr (h m hm0)
    rw [gap] at hle
    have he : r - m = 0 := by
      by_contra hn
      exact (not_lt_of_ge hle) (mul_pos hc (sq_pos_of_ne_zero hn))
    rw [sub_eq_zero.mp he, hm]
  · intro he x _
    have hr : r = m := mul_left_cancel₀ hc'.ne' (he.trans hm.symm)
    rw [hr, ← sub_nonneg, gap]
    exact mul_nonneg hc.le (sq_nonneg _)

private lemma prefers_disclosure {δ : ℝ} (hδ : 0 < δ) (v p r θ : ℝ) :
    utilHide v p θ ≤ utilDisclose v δ p r θ ↔ r ≤ θ := by
  calc
    _ ↔ r * δ ≤ θ * δ := by
      unfold utilHide utilDisclose
      constructor <;> intro h <;> linarith only [h]
    _ ↔ _ := mul_le_mul_iff_left₀ hδ

private lemma willing_to_disclose {δ : ℝ} (hδ : δ < 1) (v p r θ : ℝ) :
    0 ≤ utilDisclose v δ p r θ ↔ θ ≤ (v - p - r * δ) / (1 - δ) := by
  rw [le_div_iff₀ (sub_pos.mpr hδ)]
  unfold utilDisclose
  constructor <;> intro h <;> linarith only [h]

private lemma disclosure_length {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 0 ≤ r)
    (v p : ℝ) :
    discloseQty v δ p r = max (min ((v - p - r * δ) / (1 - δ)) 1 - r) 0 := by
  have he : {θ : ℝ | θ ∈ Set.Icc 0 1 ∧ utilHide v p θ ≤ utilDisclose v δ p r θ ∧
      0 ≤ utilDisclose v δ p r θ} = Set.Icc r (min ((v - p - r * δ) / (1 - δ)) 1) := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, prefers_disclosure hδ0,
      willing_to_disclose hδ1, le_min_iff]
    exact ⟨fun ⟨⟨_, hu⟩, hl, hb⟩ => ⟨hl, hb, hu⟩,
      fun ⟨hl, hb, hu⟩ => ⟨⟨hr.trans hl, hu⟩, hl, hb⟩⟩
  rw [discloseQty, he, Real.volume_Icc, ENNReal.toReal_ofReal']

private lemma demand_length {δ v p r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 0 ≤ r)
    (ht : r ≤ min ((v - p - r * δ) / (1 - δ)) 1) :
    demand true v δ p r = min ((v - p - r * δ) / (1 - δ)) 1 := by
  have he : {θ : ℝ | θ ∈ Set.Icc 0 1 ∧ 0 ≤ buyUtil true v δ p r θ} =
      Set.Icc 0 (min ((v - p - r * δ) / (1 - δ)) 1) := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, buyUtil, if_true, le_max_iff]
    constructor
    · rintro ⟨⟨hl, hu⟩, hb⟩
      refine ⟨hl, ?_⟩
      rcases le_total θ r with h | h
      · exact h.trans ht
      · have hd := hb.elim (fun hh => hh.trans ((prefers_disclosure hδ0 v p r θ).mpr h)) id
        exact le_min ((willing_to_disclose hδ1 v p r θ).mp hd) hu
    · rintro ⟨hl, hu⟩
      obtain ⟨hb, h1⟩ := le_min_iff.mp hu
      exact ⟨⟨hl, h1⟩, Or.inr ((willing_to_disclose hδ1 v p r θ).mpr hb)⟩
  rw [demand, he, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (hr.trans ht)]

private lemma ree_conditions {c δ v p s r : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hp : p ≤ v) :
    IsREE .R true v c δ p s r ↔
      0 ≤ s ∧ 2 * c * r = δ * s ∧ s + r = min ((v - p - r * δ) / (1 - δ)) 1 := by
  have hc' : 0 < 2 * c := by positivity
  have nonneg (hs : 0 ≤ s) (hb : 2 * c * r = δ * s) : 0 ≤ r := by
    rw [← mul_nonneg_iff_of_pos_left hc', hb]
    exact mul_nonneg hδ0.le hs
  change (IsMaxOn (fun x => dataProfit c δ s x) (Set.Ici 0) r ∧ s = discloseQty v δ p r) ↔ _
  constructor
  · rintro ⟨hm, hq⟩
    have hs : 0 ≤ s := by rw [hq]; exact ENNReal.toReal_nonneg
    have hb := (best_response hc hδ0 hs).mp hm
    refine ⟨hs, hb, ?_⟩
    rw [disclosure_length hδ0 hδ1 (nonneg hs hb)] at hq
    have ht : r ≤ min ((v - p - r * δ) / (1 - δ)) 1 := by
      by_contra! h
      rw [max_eq_right (sub_nonpos.mpr h.le)] at hq
      have hr : r = 0 := by
        apply mul_left_cancel₀ hc'.ne'
        rw [hb, hq, mul_zero, mul_zero]
      rw [hr, zero_mul, sub_zero] at h
      exact (not_lt_of_ge (le_min (div_nonneg (sub_nonneg.mpr hp)
        (sub_nonneg.mpr hδ1.le)) zero_le_one)) h
    rw [max_eq_left (sub_nonneg.mpr ht)] at hq
    exact eq_sub_iff_add_eq.mp hq
  · rintro ⟨hs, hb, ht⟩
    refine ⟨(best_response hc hδ0 hs).mpr hb, ?_⟩
    rw [disclosure_length hδ0 hδ1 (nonneg hs hb), ← ht, add_sub_cancel_right, max_eq_left hs]

private lemma capped_eq (t a : ℝ) :
    t = min a 1 ↔ t ≤ a ∧ t ≤ 1 ∧ (t = a ∨ t = 1) := by
  constructor
  · intro h
    rw [h]
    exact ⟨min_le_left _ _, min_le_right _ _, min_choice _ _⟩
  · rintro ⟨ha, h1, h | h⟩
    · exact le_antisymm (le_min ha h1) ((min_le_left _ _).trans h.ge)
    · exact le_antisymm (le_min ha h1) ((min_le_right _ _).trans h.ge)

private lemma clear_cutoff {c δ s r : ℝ} (x : ℝ) (hδ1 : δ < 1)
    (hZ : 0 < Zc c δ) (hD : 0 < 2 * c * (1 - δ) + δ) (hb : 2 * c * r = δ * s) :
    s + r = min ((x - r * δ) / (1 - δ)) 1 ↔
      s + r = min (x * Zc c δ / (2 * c * (1 - δ) + δ)) 1 := by
  have h : (s + r) * (2 * c * (1 - δ) + δ) =
      ((s + r) * (1 - δ) + r * δ) * Zc c δ := by
    unfold Zc
    linear_combination -δ * hb
  have hd := sub_pos.mpr hδ1
  rw [capped_eq, capped_eq, le_div_iff₀ hd, eq_div_iff hd.ne', le_div_iff₀ hD,
    eq_div_iff hD.ne', h, mul_le_mul_iff_left₀ hZ, le_sub_iff_add_le, eq_sub_iff_add_eq]
  have inj (a b : ℝ) : a * Zc c δ = b * Zc c δ ↔ a = b :=
    ⟨mul_right_cancel₀ hZ.ne', fun he => by rw [he]⟩
  rw [inj]

private lemma split_total {c δ s r y : ℝ} (x : ℝ) (hZ : 0 < Zc c δ) (hy : 0 < y) :
    (2 * c * r = δ * s ∧ s + r = x * Zc c δ / y) ↔
      s = 2 * c * x / y ∧ r = δ * x / y := by
  rw [eq_div_iff hy.ne', eq_div_iff hy.ne', eq_div_iff hy.ne']
  unfold Zc at *
  constructor
  · rintro ⟨hb, ht⟩
    constructor
    · apply mul_left_cancel₀ hZ.ne'
      linear_combination 2 * c * ht - y * hb
    · apply mul_left_cancel₀ hZ.ne'
      linear_combination δ * ht + y * hb
  · rintro ⟨hs, hr⟩
    constructor
    · apply mul_right_cancel₀ hy.ne'
      linear_combination 2 * c * hr - δ * hs
    · linear_combination hs + hr

theorem solution (c δ v p s r : ℝ) (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hv : 0 < v)
    (hp : p ≤ v) :
    (IsREE .R true v c δ p s r ↔
      ((v - p) * Zc c δ ≤ 2 * c * (1 - δ) + δ ∧
          s = 2 * c * (v - p) / (2 * c * (1 - δ) + δ) ∧
          r = δ * (v - p) / (2 * c * (1 - δ) + δ)) ∨
        (2 * c * (1 - δ) + δ < (v - p) * Zc c δ ∧
          s = 2 * c / Zc c δ ∧ r = δ / Zc c δ)) ∧
    (IsREE .R true v c δ p s r →
      demand true v δ p r = min ((v - p) * Zc c δ / (2 * c * (1 - δ) + δ)) 1) := by
  have hZ : 0 < Zc c δ := by unfold Zc; positivity
  have hd := sub_pos.mpr hδ1
  have hD : 0 < 2 * c * (1 - δ) + δ := by positivity
  have hx := sub_nonneg.mpr hp
  have model : IsREE .R true v c δ p s r ↔
      2 * c * r = δ * s ∧ s + r = min ((v - p) * Zc c δ / (2 * c * (1 - δ) + δ)) 1 := by
    rw [ree_conditions hc hδ0 hδ1 hp]
    constructor
    · rintro ⟨_, hb, ht⟩
      exact ⟨hb, (clear_cutoff _ hδ1 hZ hD hb).mp ht⟩
    · rintro ⟨hb, ht⟩
      refine ⟨?_, hb, (clear_cutoff _ hδ1 hZ hD hb).mpr ht⟩
      have hsum : 0 ≤ s + r := by
        rw [ht]
        exact le_min (div_nonneg (mul_nonneg hx hZ.le) hD.le) zero_le_one
      have he : Zc c δ * s = 2 * c * (s + r) := by
        unfold Zc
        linear_combination -hb
      rw [← mul_nonneg_iff_of_pos_left hZ, he]
      exact mul_nonneg (by positivity) hsum
  refine ⟨model.trans ?_, ?_⟩
  · by_cases h : (v - p) * Zc c δ ≤ 2 * c * (1 - δ) + δ
    · have hq : (v - p) * Zc c δ / (2 * c * (1 - δ) + δ) ≤ 1 := by
        rw [div_le_iff₀ hD, one_mul]
        exact h
      simp only [min_eq_left hq, h, not_lt.mpr h, true_and, false_and, or_false]
      exact split_total _ hZ hD
    · have hl := lt_of_not_ge h
      have hq : 1 ≤ (v - p) * Zc c δ / (2 * c * (1 - δ) + δ) := by
        rw [le_div_iff₀ hD, one_mul]
        exact hl.le
      simp only [min_eq_right hq, h, hl, false_and, true_and, false_or]
      simpa only [one_mul, mul_one, div_self hZ.ne'] using
        (split_total (s := s) (r := r) 1 hZ hZ)
  · intro h
    obtain ⟨hs, hb, ht⟩ := (ree_conditions hc hδ0 hδ1 hp).mp h
    have hr : 0 ≤ r := by
      rw [← mul_nonneg_iff_of_pos_left (show 0 < 2 * c by positivity), hb]
      exact mul_nonneg hδ0.le hs
    have hrt := (le_add_of_nonneg_left hs : r ≤ s + r).trans ht.le
    rw [demand_length hδ0 hδ1 hr hrt, ← ht]
    exact (model.mp h).2
