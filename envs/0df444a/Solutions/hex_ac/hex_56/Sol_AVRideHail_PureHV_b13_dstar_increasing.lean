-- Prove2me | solution 1 for AVRideHail.PureHV.b13_dstar_increasing
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:46:32.891005+00:00
-- url     : https://prove2.me/submissions/c9c339fc-6113-44f2-a0ab-fa567e6b2497

import Definitions.hex_b1.hex_f7.Def_AVRideHail_PureHV_Model
import Mathlib

open AVRideHail.PureHV

namespace A_AV

lemma aTilde_nonneg (P : MarketParams) (ha : 0 < P.a) (hr0 : 0 ≤ P.r) : 0 ≤ aTilde P := by
  unfold aTilde
  have := Real.rpow_nonneg hr0 (1 / (P.r + 1))
  have := Real.rpow_nonneg ha.le (1 / (P.r + 1))
  have := Real.rpow_nonneg hr0 (-P.r / (P.r + 1))
  positivity

lemma nMin_strictMono (P : MarketParams) (ha : 0 < P.a) (hr0 : 0 ≤ P.r) (ht2 : 0 < P.t2)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : nMin P x < nMin P y := by
  unfold nMin
  have h1 : x ^ (1 / (P.r + 1)) ≤ y ^ (1 / (P.r + 1)) :=
    Real.rpow_le_rpow hx hxy.le (by positivity)
  have h2 := aTilde_nonneg P ha hr0
  have h3 : aTilde P * x ^ (1 / (P.r + 1)) ≤ aTilde P * y ^ (1 / (P.r + 1)) :=
    mul_le_mul_of_nonneg_left h1 h2
  nlinarith

lemma nMin_nonneg (P : MarketParams) (ha : 0 < P.a) (hr0 : 0 ≤ P.r) (ht2 : 0 < P.t2)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ nMin P x := by
  unfold nMin
  have := aTilde_nonneg P ha hr0
  have := Real.rpow_nonneg hx (1 / (P.r + 1))
  positivity

lemma nMin_pos (P : MarketParams) (ha : 0 < P.a) (hr0 : 0 ≤ P.r) (ht2 : 0 < P.t2)
    {x : ℝ} (hx : 0 < x) : 0 < nMin P x := by
  have h0 : nMin P 0 = 0 := by
    unfold nMin; rw [Real.zero_rpow (by have : 0 < P.r + 1 := (by linarith); positivity)]; ring
  have := nMin_strictMono P ha hr0 ht2 le_rfl hx
  linarith

lemma hvCost_strictMono (P : MarketParams) (ha : 0 < P.a) (hr0 : 0 ≤ P.r) (ht2 : 0 < P.t2)
    (hw0 : 0 < P.w0) (halpha : 0 ≤ P.alpha) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    hvCost P x < hvCost P y := by
  unfold hvCost wage
  have h1 := nMin_strictMono P ha hr0 ht2 hx hxy
  have h2 := nMin_nonneg P ha hr0 ht2 hx
  nlinarith [mul_le_mul_of_nonneg_left h1.le halpha]

lemma revenue_anti (P : MarketParams) (ht2 : 0 < P.t2) (hV : 0 < P.V) {m x y : ℝ} (hm : 0 < m)
    (hx : m / 2 ≤ x) (hxy : x < y) : revenue P m y < revenue P m x := by
  unfold revenue priceFn
  have key : P.V * (x * (1 - x / m) - y * (1 - y / m)) * P.t2 =
      P.V * P.t2 * ((y - x) * ((x + y) / m - 1)) := by ring
  have h1 : 0 < (x + y) / m - 1 := by
    rw [sub_pos, one_lt_div hm]; linarith
  have : 0 < P.V * P.t2 * ((y - x) * ((x + y) / m - 1)) := by
    have := mul_pos (sub_pos.2 hxy) h1; positivity
  nlinarith

/-- `g = revenue - cost` is strictly antitone on `[m/2, ∞)`. -/
lemma g_anti (P : MarketParams) (ha : 0 < P.a) (hr0 : 0 ≤ P.r) (ht2 : 0 < P.t2) (hV : 0 < P.V)
    (hw0 : 0 < P.w0) (halpha : 0 ≤ P.alpha) {m x y : ℝ} (hm : 0 < m)
    (hx : m / 2 ≤ x) (hxy : x < y) :
    revenue P m y - hvCost P y < revenue P m x - hvCost P x := by
  have := revenue_anti P ht2 hV hm hx hxy
  have := hvCost_strictMono P ha hr0 ht2 hw0 halpha (by linarith : 0 ≤ x) hxy
  linarith

lemma cont (P : MarketParams) (hr0 : 0 ≤ P.r) (m : ℝ) :
    Continuous (fun d => revenue P m d - hvCost P d) := by
  have hc : Continuous (fun d : ℝ => d ^ (1 / (P.r + 1))) :=
    Real.continuous_rpow_const (by have : 0 < P.r + 1 := (by linarith); positivity)
  unfold revenue priceFn hvCost wage nMin
  fun_prop

lemma b11 (P : MarketParams) (ha : 0 < P.a) (hr0 : 0 ≤ P.r)
    (ht2 : 0 < P.t2) (hV : 0 < P.V) (hw0 : 0 < P.w0) (halpha : 0 ≤ P.alpha)
    (m : ℝ) (hm : 0 < m) (hloose : LooseMarket P m) :
    ∃ d, m / 2 < d ∧ d < m ∧ IsMaxStableEq P m d ∧
      ∀ d' ∈ Set.Icc (m / 2) m, revenue P m d' = hvCost P d' → d' = d := by
  set g := fun d => revenue P m d - hvCost P d with hg
  have g1 : 0 < g (m / 2) := by simp only [hg]; unfold LooseMarket at hloose; linarith
  have g2 : g m < 0 := by
    simp only [hg]
    have : revenue P m m = 0 := by unfold revenue priceFn; field_simp; ring
    have : 0 < hvCost P m := by
      unfold hvCost wage
      have := nMin_pos P ha hr0 ht2 hm
      have := nMin_nonneg P ha hr0 ht2 hm.le
      positivity
    linarith
  obtain ⟨d, hdI, hd0⟩ : ∃ d ∈ Set.Icc (m / 2) m, g d = 0 :=
    intermediate_value_Icc' (by linarith) (cont P hr0 m).continuousOn ⟨g2.le, g1.le⟩
  have hd1 : m / 2 < d := by
    rcases eq_or_lt_of_le hdI.1 with h | h
    · rw [← h] at hd0; linarith
    · exact h
  have hd2 : d < m := by
    rcases eq_or_lt_of_le hdI.2 with h | h
    · rw [h] at hd0; linarith
    · exact h
  have hroot : revenue P m d = hvCost P d := by simp only [hg] at hd0; linarith
  have uniq : ∀ d' ∈ Set.Icc (m / 2) m, revenue P m d' = hvCost P d' → d' = d := by
    intro d' hd' hr
    rcases lt_trichotomy d' d with h | h | h
    · have := g_anti P ha hr0 ht2 hV hw0 halpha hm hd'.1 h; linarith
    · exact h
    · have := g_anti P ha hr0 ht2 hV hw0 halpha hm hdI.1 h; linarith
  refine ⟨d, hd1, hd2, ⟨⟨⟨by linarith, hd2.le, hroot⟩, ?_⟩, ?_⟩, uniq⟩
  · rintro ⟨ε, hε, _, hεm, _, h2⟩
    have := g_anti P ha hr0 ht2 hV hw0 halpha hm hdI.1 (by linarith : d < d + ε)
    linarith
  · rintro x ⟨⟨hx0, hxm, hx⟩, _⟩
    by_contra hlt
    rw [not_le] at hlt
    have := uniq x ⟨by linarith, hxm⟩ hx
    linarith

end A_AV

theorem solution (P : MarketParams) (ha : 0 < P.a) (hr0 : 0 ≤ P.r)
    (hr1 : P.r < 1) (ht2 : 0 < P.t2) (hV : 0 < P.V) (hw0 : 0 < P.w0) (halpha : 0 ≤ P.alpha)
    (m m' : ℝ) (hm : 0 < m) (hmm' : m < m') (hloose : LooseMarket P m)
    (hloose' : LooseMarket P m') (d d' : ℝ) (hd : IsMaxStableEq P m d)
    (hd' : IsMaxStableEq P m' d') :
    d < d' := by
  obtain ⟨d0, h1, h2, h3, _⟩ := A_AV.b11 P ha hr0 ht2 hV hw0 halpha m hm hloose
  obtain ⟨d1, h1', h2', h3', h4'⟩ := A_AV.b11 P ha hr0 ht2 hV hw0 halpha m' (by linarith) hloose'
  have e : d = d0 := hd.unique h3
  have e' : d' = d1 := hd'.unique h3'
  subst e e'
  have hroot : revenue P m d = hvCost P d := h3.1.1.2.2
  have hroot' : revenue P m' d' = hvCost P d' := h3'.1.1.2.2
  by_contra hle
  rw [not_lt] at hle
  -- d ∈ [m'/2, m') since d' ≤ d and d < m < m'
  have hdm : m' / 2 ≤ d := by linarith
  have hrev : revenue P m d < revenue P m' d := by
    unfold revenue priceFn
    have hdpos : 0 < d := by linarith
    have : d / m' < d / m := div_lt_div_of_pos_left hdpos hm hmm'
    have : 0 < d * P.V * P.t2 := by positivity
    nlinarith
  rcases eq_or_lt_of_le hle with h | h
  · subst h; linarith
  · have := A_AV.g_anti P ha hr0 ht2 hV hw0 halpha (by linarith : 0 < m') h1'.le h
    linarith
