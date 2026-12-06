-- Prove2me | solution 1 for ShippingContracts.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T22:48:11.240838+00:00
-- url     : https://prove2.me/submissions/bbdd7153-d920-4e98-9586-4b2af9f04e2f

import Mathlib
import Definitions.hex_2a.hex_6d.Def_ShippingContracts_Model

open MeasureTheory ProbabilityTheory

namespace ShippingContracts.EqThreeFour

/-- The newsvendor cost `G(q) = E[c_o (q − D)⁺ + a (D − q)⁺]`. -/
noncomputable def nvCost (μ : Measure ℝ) (co a q : ℝ) : ℝ :=
  ∫ x, (co * max (q - x) 0 + a * max (x - q) 0) ∂μ

lemma nv_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a q : ℝ) :
    Integrable (fun x => co * max (q - x) 0 + a * max (x - q) 0) μ := by
  have h1 : Integrable (fun x : ℝ => q - x) μ := (integrable_const q).sub hint
  have h2 : Integrable (fun x : ℝ => x - q) μ := hint.sub (integrable_const q)
  exact (h1.pos_part.const_mul co).add (h2.pos_part.const_mul a)

lemma nv_pointwise (co a q y x : ℝ) (hco : 0 ≤ co) (ha : 0 ≤ a) :
    (y - q) * ((co + a) * (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a) ≤
      (co * max (y - x) 0 + a * max (x - y) 0) - (co * max (q - x) 0 + a * max (x - q) 0) := by
  by_cases hx : x ≤ q
  · rw [Set.indicator_of_mem (Set.mem_Iic.2 hx), max_eq_left (by linarith : (0:ℝ) ≤ q - x),
      max_eq_right (by linarith : x - q ≤ 0)]
    have h1 : y - x ≤ max (y - x) 0 := le_max_left _ _
    have h2 : (0:ℝ) ≤ max (x - y) 0 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 hco, mul_nonneg ha h2]
  · rw [not_le] at hx
    rw [Set.indicator_of_notMem (by simpa using hx), max_eq_right (by linarith : q - x ≤ 0),
      max_eq_left (by linarith : (0:ℝ) ≤ x - q)]
    have h1 : x - y ≤ max (x - y) 0 := le_max_left _ _
    have h2 : (0:ℝ) ≤ max (y - x) 0 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_nonneg hco h2]

/-- Subgradient inequality: `G(y) − G(q) ≥ (y − q)((c_o + a) F(q) − a)`. -/
lemma nv_subgrad (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a : ℝ) (hco : 0 ≤ co) (ha : 0 ≤ a) (q y : ℝ) :
    (y - q) * ((co + a) * cdf μ q - a) ≤ nvCost μ co a y - nvCost μ co a q := by
  unfold nvCost
  rw [← integral_sub (nv_integrable μ hint co a y) (nv_integrable μ hint co a q)]
  have hind : Integrable (fun x => (y - q) * ((co + a) *
      (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a)) μ :=
    (((integrable_const (1:ℝ)).indicator measurableSet_Iic).const_mul (co + a)
      |>.sub (integrable_const a)).const_mul (y - q)
  have hcalc : ∫ x, (y - q) * ((co + a) *
      (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a) ∂μ = (y - q) * ((co + a) * cdf μ q - a) := by
    rw [integral_const_mul, integral_sub
      (((integrable_const (1:ℝ)).indicator measurableSet_Iic).const_mul (co + a))
      (integrable_const a), integral_const_mul, integral_indicator_const _ measurableSet_Iic,
      integral_const, cdf_eq_real]
    simp
  rw [← hcalc]
  exact integral_mono hind ((nv_integrable μ hint co a y).sub (nv_integrable μ hint co a q))
    (fun x => nv_pointwise co a q y x hco ha)

lemma cdf_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) : cdf μ 0 = 0 := by
  have hneg : ∀ x < (0:ℝ), cdf μ x = 0 := by
    intro x hx
    rw [cdf_eq_real]
    have h0 : μ {y : ℝ | ¬ 0 ≤ y} = 0 := ae_iff.1 hD.nonneg
    have : μ (Set.Iic x) = 0 :=
      measure_mono_null (fun y hy => by simp at hy ⊢; linarith) h0
    simp [Measure.real, this]
  have hcl : IsClosed {x : ℝ | cdf μ x = 0} := isClosed_eq hD.continuous_cdf continuous_const
  have hsub : closure (Set.Iio (0:ℝ)) ⊆ {x : ℝ | cdf μ x = 0} :=
    hcl.closure_subset_iff.2 (fun x hx => hneg x hx)
  rw [closure_Iio] at hsub
  exact hsub (Set.mem_Iic.2 le_rfl)

/-- Every `t ∈ [0, 1)` is `F(q)` for some `q ≥ 0`. -/
lemma exists_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : ∃ q : ℝ, 0 ≤ q ∧ cdf μ q = t := by
  obtain ⟨R, hR⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht1)).exists_forall_of_atTop
  set R' := max R 0
  have hR' : t < cdf μ R' := hR R' (le_max_left _ _)
  have hmem : t ∈ Set.Icc (cdf μ 0) (cdf μ R') := by
    rw [cdf_zero μ hD]; exact ⟨ht0, hR'.le⟩
  obtain ⟨q, hq, hqt⟩ := intermediate_value_Icc (le_max_right R 0)
    hD.continuous_cdf.continuousOn hmem
  exact ⟨q, hq.1, hqt⟩

/-- Newsvendor comparison: with `c_o > 0`, `a ≥ 0` and `F(q*) = a/(a + c_o)`, `q* ≥ 0`,
`q*` minimizes `G`, and strictly so against every `q ≥ 0` with `F(q) ≠ F(q*)`. -/
lemma nv_argmin (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (co a : ℝ) (hco : 0 < co) (ha : 0 ≤ a) (qs : ℝ) (hqs0 : 0 ≤ qs)
    (hqs : cdf μ qs = a / (a + co)) :
    (∀ y, nvCost μ co a qs ≤ nvCost μ co a y) ∧
    (∀ q, 0 ≤ q → cdf μ q ≠ a / (a + co) → nvCost μ co a qs < nvCost μ co a q) := by
  have hpos : 0 < a + co := by linarith
  have hh : (co + a) * cdf μ qs - a = 0 := by
    rw [hqs]; field_simp; ring
  have ht1 : a / (a + co) < 1 := by rw [div_lt_one hpos]; linarith
  have sg := nv_subgrad μ hD.integrable co a hco.le ha
  refine ⟨fun y => by have := sg qs y; rw [hh, mul_zero] at this; linarith, ?_⟩
  intro q hq0 hne
  set m := (q + qs) / 2
  have hm0 : 0 ≤ m := by positivity
  have h2 := sg qs m
  rw [hh, mul_zero] at h2
  have h3 := sg m q
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `F(q) < t`, so `q < q*` and `F(m) < t`
    have hqlt : q < qs := by
      by_contra h; rw [not_lt] at h
      have := monotone_cdf μ h; linarith
    have hFm : cdf μ m < cdf μ qs := by
      have hle : cdf μ m ≤ cdf μ qs := monotone_cdf μ (by simp only [m]; linarith)
      exact hD.strictMonoOn_cdf ⟨hm0, by linarith⟩ ⟨hqs0, by linarith⟩
        (by simp only [m]; linarith)
    have : 0 < (q - m) * ((co + a) * cdf μ m - a) := by
      apply mul_pos_of_neg_of_neg
      · simp only [m]; linarith
      · have : (co + a) * cdf μ m < (co + a) * cdf μ qs :=
          mul_lt_mul_of_pos_left hFm (by linarith)
        linarith
    linarith
  · have hqgt : qs < q := by
      by_contra h; rw [not_lt] at h
      have := monotone_cdf μ h; linarith
    have hFm : cdf μ qs < cdf μ m := by
      by_cases h1 : cdf μ m < 1
      · exact hD.strictMonoOn_cdf ⟨hqs0, by linarith⟩ ⟨hm0, h1⟩ (by simp only [m]; linarith)
      · rw [not_lt] at h1; linarith
    have : 0 < (q - m) * ((co + a) * cdf μ m - a) := by
      apply mul_pos
      · simp only [m]; linarith
      · have : (co + a) * cdf μ qs < (co + a) * cdf μ m :=
          mul_lt_mul_of_pos_left hFm (by linarith)
        linarith
    linarith

lemma sellerProfit_flat (P : Params) (μ : Measure ℝ) (ν r q : ℝ) :
    sellerProfit P μ ⟨ν, 0, 0⟩ r q =
      (∫ x, x ∂μ) * (P.p - P.cProc - ν) - nvCost μ P.co (P.cu - ν) q := by
  simp [sellerProfit, nvCost]

end ShippingContracts.EqThreeFour

open ShippingContracts ShippingContracts.EqThreeFour in
theorem sc_eq_3_4 (P : Params) (hPr : P.Prices)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) (ν : ℝ) (hν : ν ≤ P.cu) :
    (∃ q : ℝ, 0 ≤ q ∧ cdf μ q = (P.cu - ν) / ((P.cu - ν) + P.co)) ∧
    ∀ r q : ℝ, SellerBR P μ ⟨ν, 0, 0⟩ r q ↔
      (0 ≤ r ∧ 0 ≤ q ∧ cdf μ q = (P.cu - ν) / ((P.cu - ν) + P.co)) := by
  have hco : 0 < P.co := by have := hPr.s_lt_cProc; unfold Params.co; linarith
  have ha : 0 ≤ P.cu - ν := by linarith
  have hpos : 0 < (P.cu - ν) + P.co := by linarith
  have hex : ∃ q : ℝ, 0 ≤ q ∧ cdf μ q = (P.cu - ν) / ((P.cu - ν) + P.co) :=
    exists_quantile μ hD _ (div_nonneg ha hpos.le) (by rw [div_lt_one hpos]; linarith)
  refine ⟨hex, fun r q => ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩⟩
  · obtain ⟨qs, hqs0, hqs⟩ := hex
    by_contra hne
    have hlt := (nv_argmin μ hD P.co (P.cu - ν) hco ha qs hqs0 hqs).2 q h.2.1 hne
    have := h.2.2 r qs h.1 hqs0
    rw [sellerProfit_flat, sellerProfit_flat] at this
    linarith
  · intro r' q' _ _
    have := (nv_argmin μ hD P.co (P.cu - ν) hco ha q h.2.1 h.2.2).1 q'
    rw [sellerProfit_flat, sellerProfit_flat]
    linarith

namespace ShippingContracts.PropThree

/-- The newsvendor cost `G(q) = E[c_o (q − D)⁺ + a (D − q)⁺]`. -/
noncomputable def nvCost (μ : Measure ℝ) (co a q : ℝ) : ℝ :=
  ∫ x, (co * max (q - x) 0 + a * max (x - q) 0) ∂μ

lemma nv_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a q : ℝ) :
    Integrable (fun x => co * max (q - x) 0 + a * max (x - q) 0) μ := by
  have h1 : Integrable (fun x : ℝ => q - x) μ := (integrable_const q).sub hint
  have h2 : Integrable (fun x : ℝ => x - q) μ := hint.sub (integrable_const q)
  exact (h1.pos_part.const_mul co).add (h2.pos_part.const_mul a)

lemma nv_pointwise (co a q y x : ℝ) (hco : 0 ≤ co) (ha : 0 ≤ a) :
    (y - q) * ((co + a) * (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a) ≤
      (co * max (y - x) 0 + a * max (x - y) 0) - (co * max (q - x) 0 + a * max (x - q) 0) := by
  by_cases hx : x ≤ q
  · rw [Set.indicator_of_mem (Set.mem_Iic.2 hx), max_eq_left (by linarith : (0:ℝ) ≤ q - x),
      max_eq_right (by linarith : x - q ≤ 0)]
    have h1 : y - x ≤ max (y - x) 0 := le_max_left _ _
    have h2 : (0:ℝ) ≤ max (x - y) 0 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 hco, mul_nonneg ha h2]
  · rw [not_le] at hx
    rw [Set.indicator_of_notMem (by simpa using hx), max_eq_right (by linarith : q - x ≤ 0),
      max_eq_left (by linarith : (0:ℝ) ≤ x - q)]
    have h1 : x - y ≤ max (x - y) 0 := le_max_left _ _
    have h2 : (0:ℝ) ≤ max (y - x) 0 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_nonneg hco h2]

/-- Subgradient inequality: `G(y) − G(q) ≥ (y − q)((c_o + a) F(q) − a)`. -/
lemma nv_subgrad (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a : ℝ) (hco : 0 ≤ co) (ha : 0 ≤ a) (q y : ℝ) :
    (y - q) * ((co + a) * cdf μ q - a) ≤ nvCost μ co a y - nvCost μ co a q := by
  unfold nvCost
  rw [← integral_sub (nv_integrable μ hint co a y) (nv_integrable μ hint co a q)]
  have hind : Integrable (fun x => (y - q) * ((co + a) *
      (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a)) μ :=
    (((integrable_const (1:ℝ)).indicator measurableSet_Iic).const_mul (co + a)
      |>.sub (integrable_const a)).const_mul (y - q)
  have hcalc : ∫ x, (y - q) * ((co + a) *
      (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a) ∂μ = (y - q) * ((co + a) * cdf μ q - a) := by
    rw [integral_const_mul, integral_sub
      (((integrable_const (1:ℝ)).indicator measurableSet_Iic).const_mul (co + a))
      (integrable_const a), integral_const_mul, integral_indicator_const _ measurableSet_Iic,
      integral_const, cdf_eq_real]
    simp
  rw [← hcalc]
  exact integral_mono hind ((nv_integrable μ hint co a y).sub (nv_integrable μ hint co a q))
    (fun x => nv_pointwise co a q y x hco ha)

lemma cdf_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) : cdf μ 0 = 0 := by
  have hneg : ∀ x < (0:ℝ), cdf μ x = 0 := by
    intro x hx
    rw [cdf_eq_real]
    have h0 : μ {y : ℝ | ¬ 0 ≤ y} = 0 := ae_iff.1 hD.nonneg
    have : μ (Set.Iic x) = 0 :=
      measure_mono_null (fun y hy => by simp at hy ⊢; linarith) h0
    simp [Measure.real, this]
  have hcl : IsClosed {x : ℝ | cdf μ x = 0} := isClosed_eq hD.continuous_cdf continuous_const
  have hsub : closure (Set.Iio (0:ℝ)) ⊆ {x : ℝ | cdf μ x = 0} :=
    hcl.closure_subset_iff.2 (fun x hx => hneg x hx)
  rw [closure_Iio] at hsub
  exact hsub (Set.mem_Iic.2 le_rfl)

/-- Every `t ∈ [0, 1)` is `F(q)` for some `q ≥ 0`. -/
lemma exists_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : ∃ q : ℝ, 0 ≤ q ∧ cdf μ q = t := by
  obtain ⟨R, hR⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht1)).exists_forall_of_atTop
  set R' := max R 0
  have hR' : t < cdf μ R' := hR R' (le_max_left _ _)
  have hmem : t ∈ Set.Icc (cdf μ 0) (cdf μ R') := by
    rw [cdf_zero μ hD]; exact ⟨ht0, hR'.le⟩
  obtain ⟨q, hq, hqt⟩ := intermediate_value_Icc (le_max_right R 0)
    hD.continuous_cdf.continuousOn hmem
  exact ⟨q, hq.1, hqt⟩

/-- Newsvendor comparison: with `c_o > 0`, `a ≥ 0` and `F(q*) = a/(a + c_o)`, `q* ≥ 0`,
`q*` minimizes `G`, and strictly so against every `q ≥ 0` with `F(q) ≠ F(q*)`. -/
lemma nv_argmin (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (co a : ℝ) (hco : 0 < co) (ha : 0 ≤ a) (qs : ℝ) (hqs0 : 0 ≤ qs)
    (hqs : cdf μ qs = a / (a + co)) :
    (∀ y, nvCost μ co a qs ≤ nvCost μ co a y) ∧
    (∀ q, 0 ≤ q → cdf μ q ≠ a / (a + co) → nvCost μ co a qs < nvCost μ co a q) := by
  have hpos : 0 < a + co := by linarith
  have hh : (co + a) * cdf μ qs - a = 0 := by
    rw [hqs]; field_simp; ring
  have ht1 : a / (a + co) < 1 := by rw [div_lt_one hpos]; linarith
  have sg := nv_subgrad μ hD.integrable co a hco.le ha
  refine ⟨fun y => by have := sg qs y; rw [hh, mul_zero] at this; linarith, ?_⟩
  intro q hq0 hne
  set m := (q + qs) / 2
  have hm0 : 0 ≤ m := by positivity
  have h2 := sg qs m
  rw [hh, mul_zero] at h2
  have h3 := sg m q
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `F(q) < t`, so `q < q*` and `F(m) < t`
    have hqlt : q < qs := by
      by_contra h; rw [not_lt] at h
      have := monotone_cdf μ h; linarith
    have hFm : cdf μ m < cdf μ qs := by
      have hle : cdf μ m ≤ cdf μ qs := monotone_cdf μ (by simp only [m]; linarith)
      exact hD.strictMonoOn_cdf ⟨hm0, by linarith⟩ ⟨hqs0, by linarith⟩
        (by simp only [m]; linarith)
    have : 0 < (q - m) * ((co + a) * cdf μ m - a) := by
      apply mul_pos_of_neg_of_neg
      · simp only [m]; linarith
      · have : (co + a) * cdf μ m < (co + a) * cdf μ qs :=
          mul_lt_mul_of_pos_left hFm (by linarith)
        linarith
    linarith
  · have hqgt : qs < q := by
      by_contra h; rw [not_lt] at h
      have := monotone_cdf μ h; linarith
    have hFm : cdf μ qs < cdf μ m := by
      by_cases h1 : cdf μ m < 1
      · exact hD.strictMonoOn_cdf ⟨hqs0, by linarith⟩ ⟨hm0, h1⟩ (by simp only [m]; linarith)
      · rw [not_lt] at h1; linarith
    have : 0 < (q - m) * ((co + a) * cdf μ m - a) := by
      apply mul_pos
      · simp only [m]; linarith
      · have : (co + a) * cdf μ qs < (co + a) * cdf μ m :=
          mul_lt_mul_of_pos_left hFm (by linarith)
        linarith
    linarith

/-- The shipper's capacity cost `L(c) = u·c + u' E[(min(q, D) − c)⁺]`. -/
noncomputable def capCost (P : Params) (μ : Measure ℝ) (q c : ℝ) : ℝ :=
  P.u * c + P.uE * ∫ x, max (min q x - c) 0 ∂μ

lemma capCost_ge (P : Params) (μ : Measure ℝ) (q c : ℝ) (hc : q ≤ c) :
    capCost P μ q c = P.u * c := by
  unfold capCost
  have : (fun x => max (min q x - c) 0) = fun _ => (0:ℝ) := by
    funext x; exact max_eq_right (by have := min_le_left q x; linarith)
  simp [this]

lemma capCost_le (P : Params) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (q c : ℝ) (hc : c ≤ q) :
    capCost P μ q c = nvCost μ P.u (P.uE - P.u) c + P.u * (∫ x, x ∂μ)
      - P.uE * ∫ x, max (x - q) 0 ∂μ := by
  have hJ : ∀ c, Integrable (fun x => max (x - c) 0) μ := fun c =>
    (hint.sub (integrable_const c)).pos_part
  have h1 : ∫ x, max (min q x - c) 0 ∂μ =
      (∫ x, max (x - c) 0 ∂μ) - ∫ x, max (x - q) 0 ∂μ := by
    rw [← integral_sub (hJ c) (hJ q)]
    congr 1; funext x
    simp only [max_def, min_def]; split_ifs <;> linarith
  have h2 : nvCost μ P.u (P.uE - P.u) c =
      P.u * c - P.u * (∫ x, x ∂μ) + P.uE * ∫ x, max (x - c) 0 ∂μ := by
    unfold nvCost
    have : (fun x => P.u * max (c - x) 0 + (P.uE - P.u) * max (x - c) 0) =
        fun x => (P.u * c - P.u * x) + P.uE * max (x - c) 0 := by
      funext x; simp only [max_def]
      split_ifs <;> first | linarith | (obtain rfl : x = c := by linarith); ring
    have hI : Integrable (fun x : ℝ => P.u * c - P.u * x) μ :=
      (integrable_const (P.u * c)).sub (hint.const_mul P.u)
    rw [this, integral_add hI ((hJ c).const_mul _),
      integral_sub (integrable_const _) (hint.const_mul _), integral_const_mul,
      integral_const_mul, integral_const]
    simp [integral_const_mul]
  unfold capCost; rw [h1, h2]; ring

lemma shipperBR_iff (P : Params) (μ : Measure ℝ) (κ : Contract) (r q cs : ℝ) (hcs : 0 ≤ cs)
    (hstrict : ∀ c, 0 ≤ c → c ≠ cs → capCost P μ q cs < capCost P μ q c) (cap : ℝ) :
    ShipperBR P μ κ r q cap ↔ cap = cs := by
  constructor
  · intro h
    by_contra hne
    have h1 := h.2 cs hcs
    have h2 := hstrict cap h.1 hne
    unfold shipperProfit at h1; unfold capCost at h2; linarith
  · rintro rfl
    refine ⟨hcs, fun c hc => ?_⟩
    by_cases hce : c = cap
    · rw [hce]
    · have h2 := hstrict c hc hce
      unfold shipperProfit; unfold capCost at h2; linarith

end ShippingContracts.PropThree

open ShippingContracts ShippingContracts.PropThree in
theorem sc_proposition_3 (P : Params) (hSh : P.Shipping)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) :
    (∃ c0 : ℝ, 0 ≤ c0 ∧ cdf μ c0 = (P.uE - P.u) / P.uE) ∧
    ∀ (κ : Contract) (r q c0 : ℝ), 0 ≤ q → 0 ≤ c0 → cdf μ c0 = (P.uE - P.u) / P.uE →
      ∀ cap : ℝ, ShipperBR P μ κ r q cap ↔ ((c0 ≤ q ∧ cap = c0) ∨ (q < c0 ∧ cap = q)) := by
  have hu := hSh.u_pos
  have huE : 0 < P.uE := lt_of_lt_of_le hu hSh.u_le_uE
  have ha : 0 ≤ P.uE - P.u := by linarith [hSh.u_le_uE]
  have hfr1 : (P.uE - P.u) / P.uE < 1 := by rw [div_lt_one huE]; linarith
  have hfr : (P.uE - P.u) / (P.uE - P.u + P.u) = (P.uE - P.u) / P.uE := by ring_nf
  refine ⟨exists_quantile μ hD _ (div_nonneg ha huE.le) hfr1, ?_⟩
  intro κ r q c0 hq hc0 hFc0 cap
  have hint := hD.integrable
  by_cases hcq : c0 ≤ q
  · have hstrict : ∀ c, 0 ≤ c → c ≠ c0 → capCost P μ q c0 < capCost P μ q c := by
      have hA := nv_argmin μ hD P.u (P.uE - P.u) hu ha c0 hc0 (by rw [hFc0, hfr])
      intro c hc hne
      by_cases hcq' : c ≤ q
      · have hFne : cdf μ c ≠ (P.uE - P.u) / (P.uE - P.u + P.u) := by
          rw [hfr]; intro hF
          exact hne (hD.strictMonoOn_cdf.injOn ⟨hc, by rw [hF]; exact hfr1⟩
            ⟨hc0, by rw [hFc0]; exact hfr1⟩ (hF.trans hFc0.symm))
        have := hA.2 c hc hFne
        rw [capCost_le P μ hint q c hcq', capCost_le P μ hint q c0 hcq]; linarith
      · rw [not_le] at hcq'
        have h1 := hA.1 q
        rw [capCost_ge P μ q c hcq'.le, capCost_le P μ hint q c0 hcq]
        have h2 := capCost_le P μ hint q q le_rfl
        rw [capCost_ge P μ q q le_rfl] at h2
        nlinarith
    rw [shipperBR_iff P μ κ r q c0 hc0 hstrict cap]
    constructor
    · intro h; exact Or.inl ⟨hcq, h⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · linarith
  · rw [not_le] at hcq
    have hstrict : ∀ c, 0 ≤ c → c ≠ q → capCost P μ q q < capCost P μ q c := by
      intro c hc hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hFq : cdf μ q < cdf μ c0 :=
          hD.strictMonoOn_cdf ⟨hq, by linarith [monotone_cdf μ hcq.le]⟩
            ⟨hc0, by rw [hFc0]; exact hfr1⟩ hcq
        rw [hFc0] at hFq
        have hk : P.uE * cdf μ q < P.uE - P.u := by
          have := mul_lt_mul_of_pos_left hFq huE
          rwa [mul_div_cancel₀ _ huE.ne'] at this
        have sg := nv_subgrad μ hint P.u (P.uE - P.u) hu.le ha q c
        have hpos : 0 < (c - q) * ((P.u + (P.uE - P.u)) * cdf μ q - (P.uE - P.u)) := by
          apply mul_pos_of_neg_of_neg <;> nlinarith
        rw [capCost_le P μ hint q c hlt.le, capCost_le P μ hint q q le_rfl]; linarith
      · rw [capCost_ge P μ q c hgt.le, capCost_ge P μ q q le_rfl]
        exact mul_lt_mul_of_pos_left hgt hu
    rw [shipperBR_iff P μ κ r q q hq hstrict cap]
    constructor
    · intro h; exact Or.inr ⟨hcq, h⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · linarith
      · exact h

namespace ShippingContracts.TheoremTwo

/-- The penalty term `E[p_o (r − S)⁺ + p_u (S − r)⁺]`. -/
noncomputable def pen (μ : Measure ℝ) (κ : Contract) (r q : ℝ) : ℝ :=
  ∫ x, (κ.po * max (r - min q x) 0 + κ.pu * max (min q x - r) 0) ∂μ

lemma seller_split (P : Params) (μ : Measure ℝ) (κ : Contract) (r q : ℝ) :
    sellerProfit P μ κ r q = sellerProfit P μ ⟨κ.nu, 0, 0⟩ r q - pen μ κ r q := by
  simp [sellerProfit, pen]

lemma flat_indep (P : Params) (μ : Measure ℝ) (ν r r' q : ℝ) :
    sellerProfit P μ ⟨ν, 0, 0⟩ r q = sellerProfit P μ ⟨ν, 0, 0⟩ r' q := by
  simp [sellerProfit]

lemma pen_nonneg (μ : Measure ℝ) (κ : Contract) (hpo : 0 ≤ κ.po) (hpu : 0 ≤ κ.pu) (r q : ℝ) :
    0 ≤ pen μ κ r q :=
  integral_nonneg fun _ => add_nonneg (mul_nonneg hpo (le_max_right _ _))
    (mul_nonneg hpu (le_max_right _ _))

/-- A reservation with zero penalty: `r = q` if `p_o = 0`, `r = 0` if `p_u = 0`. -/
lemma pen_zero (μ : Measure ℝ) (hnn : ∀ᵐ x ∂μ, 0 ≤ x) (κ : Contract)
    (hflat : κ.po = 0 ∨ κ.pu = 0) (q : ℝ) (hq : 0 ≤ q) :
    ∃ r : ℝ, 0 ≤ r ∧ pen μ κ r q = 0 := by
  rcases hflat with h | h
  · refine ⟨q, hq, ?_⟩
    unfold pen
    rw [h]
    have : ∀ x, (0 * max (q - min q x) 0 + κ.pu * max (min q x - q) 0) = 0 := fun x => by
      rw [show max (min q x - q) 0 = 0 from max_eq_right (by linarith [min_le_left q x])]; ring
    simp only [this, integral_zero]
  · refine ⟨0, le_rfl, ?_⟩
    unfold pen
    rw [h]
    have : (fun x => κ.po * max (0 - min q x) 0 + 0 * max (min q x - 0) 0) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hnn] with x hx
      rw [max_eq_right (by linarith [le_min hq hx])]; ring
    rw [integral_congr_ae this, integral_zero]

end ShippingContracts.TheoremTwo

open ShippingContracts ShippingContracts.TheoremTwo in
theorem sc_theorem_2 (P : Params) (hPr : P.Prices)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (κ : Contract) (hκ : Feasible P κ) (hflat : κ.po = 0 ∨ κ.pu = 0) :
    (∀ r q : ℝ, SellerBR P μ κ r q → SellerBR P μ ⟨κ.nu, 0, 0⟩ r q) ∧
    (∀ r₀ q : ℝ, SellerBR P μ ⟨κ.nu, 0, 0⟩ r₀ q → ∃ r : ℝ, SellerBR P μ κ r q) ∧
    (∀ r q : ℝ, SellerBR P μ κ r q →
      (∀ cap : ℝ, shipperProfit P μ κ r q cap = shipperProfit P μ ⟨κ.nu, 0, 0⟩ r q cap) ∧
      sellerProfit P μ κ r q = sellerProfit P μ ⟨κ.nu, 0, 0⟩ r q) := by
  obtain ⟨-, hpu, -, hpo, -⟩ := hκ
  have hpn := pen_nonneg μ κ hpo hpu
  -- at a best response to `κ`, the flat profit at any `q' ≥ 0` is at most the `κ`-profit
  have key : ∀ r q, SellerBR P μ κ r q → ∀ r' q', 0 ≤ q' →
      sellerProfit P μ ⟨κ.nu, 0, 0⟩ r' q' ≤ sellerProfit P μ κ r q := by
    intro r q h r' q' hq'
    obtain ⟨r'', hr'', hz⟩ := pen_zero μ hD.nonneg κ hflat q' hq'
    have := h.2.2 r'' q' hr'' hq'
    rw [seller_split P μ κ r'' q', hz, flat_indep P μ κ.nu r'' r' q'] at this
    linarith
  have hzero : ∀ r q, SellerBR P μ κ r q → pen μ κ r q = 0 := by
    intro r q h
    have := key r q h r q h.2.1
    rw [seller_split P μ κ r q] at this
    linarith [hpn r q]
  refine ⟨fun r q h => ⟨h.1, h.2.1, fun r' q' _ hq' => ?_⟩, fun r₀ q h => ?_,
    fun r q h => ⟨fun cap => ?_, ?_⟩⟩
  · have := key r q h r' q' hq'
    rw [seller_split P μ κ r q, hzero r q h] at this
    linarith
  · obtain ⟨r, hr, hz⟩ := pen_zero μ hD.nonneg κ hflat q h.2.1
    refine ⟨r, hr, h.2.1, fun r' q' hr' hq' => ?_⟩
    have := h.2.2 r' q' hr' hq'
    rw [seller_split P μ κ r q, hz, seller_split P μ κ r' q',
      flat_indep P μ κ.nu r r₀ q]
    linarith [hpn r' q']
  · have := hzero r q h
    unfold pen at this
    simp only [shipperProfit, this]
    simp
  · rw [seller_split P μ κ r q, hzero r q h, sub_zero]

namespace ShippingContracts.ThmFour

/-- The newsvendor cost `G(q) = E[c_o (q − D)⁺ + a (D − q)⁺]`. -/
noncomputable def nvCost (μ : Measure ℝ) (co a q : ℝ) : ℝ :=
  ∫ x, (co * max (q - x) 0 + a * max (x - q) 0) ∂μ

lemma nv_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a q : ℝ) :
    Integrable (fun x => co * max (q - x) 0 + a * max (x - q) 0) μ := by
  have h1 : Integrable (fun x : ℝ => q - x) μ := (integrable_const q).sub hint
  have h2 : Integrable (fun x : ℝ => x - q) μ := hint.sub (integrable_const q)
  exact (h1.pos_part.const_mul co).add (h2.pos_part.const_mul a)

lemma nv_pointwise (co a q y x : ℝ) (hco : 0 ≤ co) (ha : 0 ≤ a) :
    (y - q) * ((co + a) * (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a) ≤
      (co * max (y - x) 0 + a * max (x - y) 0) - (co * max (q - x) 0 + a * max (x - q) 0) := by
  by_cases hx : x ≤ q
  · rw [Set.indicator_of_mem (Set.mem_Iic.2 hx), max_eq_left (by linarith : (0:ℝ) ≤ q - x),
      max_eq_right (by linarith : x - q ≤ 0)]
    have h1 : y - x ≤ max (y - x) 0 := le_max_left _ _
    have h2 : (0:ℝ) ≤ max (x - y) 0 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 hco, mul_nonneg ha h2]
  · rw [not_le] at hx
    rw [Set.indicator_of_notMem (by simpa using hx), max_eq_right (by linarith : q - x ≤ 0),
      max_eq_left (by linarith : (0:ℝ) ≤ x - q)]
    have h1 : x - y ≤ max (x - y) 0 := le_max_left _ _
    have h2 : (0:ℝ) ≤ max (y - x) 0 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_nonneg hco h2]

/-- Subgradient inequality: `G(y) − G(q) ≥ (y − q)((c_o + a) F(q) − a)`. -/
lemma nv_subgrad (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a : ℝ) (hco : 0 ≤ co) (ha : 0 ≤ a) (q y : ℝ) :
    (y - q) * ((co + a) * cdf μ q - a) ≤ nvCost μ co a y - nvCost μ co a q := by
  unfold nvCost
  rw [← integral_sub (nv_integrable μ hint co a y) (nv_integrable μ hint co a q)]
  have hind : Integrable (fun x => (y - q) * ((co + a) *
      (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a)) μ :=
    (((integrable_const (1:ℝ)).indicator measurableSet_Iic).const_mul (co + a)
      |>.sub (integrable_const a)).const_mul (y - q)
  have hcalc : ∫ x, (y - q) * ((co + a) *
      (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a) ∂μ = (y - q) * ((co + a) * cdf μ q - a) := by
    rw [integral_const_mul, integral_sub
      (((integrable_const (1:ℝ)).indicator measurableSet_Iic).const_mul (co + a))
      (integrable_const a), integral_const_mul, integral_indicator_const _ measurableSet_Iic,
      integral_const, cdf_eq_real]
    simp
  rw [← hcalc]
  exact integral_mono hind ((nv_integrable μ hint co a y).sub (nv_integrable μ hint co a q))
    (fun x => nv_pointwise co a q y x hco ha)

lemma cdf_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) : cdf μ 0 = 0 := by
  have hneg : ∀ x < (0:ℝ), cdf μ x = 0 := by
    intro x hx
    rw [cdf_eq_real]
    have h0 : μ {y : ℝ | ¬ 0 ≤ y} = 0 := ae_iff.1 hD.nonneg
    have : μ (Set.Iic x) = 0 :=
      measure_mono_null (fun y hy => by simp at hy ⊢; linarith) h0
    simp [Measure.real, this]
  have hcl : IsClosed {x : ℝ | cdf μ x = 0} := isClosed_eq hD.continuous_cdf continuous_const
  have hsub : closure (Set.Iio (0:ℝ)) ⊆ {x : ℝ | cdf μ x = 0} :=
    hcl.closure_subset_iff.2 (fun x hx => hneg x hx)
  rw [closure_Iio] at hsub
  exact hsub (Set.mem_Iic.2 le_rfl)

/-- Every `t ∈ [0, 1)` is `F(q)` for some `q ≥ 0`. -/
lemma exists_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : ∃ q : ℝ, 0 ≤ q ∧ cdf μ q = t := by
  obtain ⟨R, hR⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht1)).exists_forall_of_atTop
  set R' := max R 0
  have hR' : t < cdf μ R' := hR R' (le_max_left _ _)
  have hmem : t ∈ Set.Icc (cdf μ 0) (cdf μ R') := by
    rw [cdf_zero μ hD]; exact ⟨ht0, hR'.le⟩
  obtain ⟨q, hq, hqt⟩ := intermediate_value_Icc (le_max_right R 0)
    hD.continuous_cdf.continuousOn hmem
  exact ⟨q, hq.1, hqt⟩

/-- Newsvendor comparison: with `c_o > 0`, `a ≥ 0` and `F(q*) = a/(a + c_o)`, `q* ≥ 0`,
`q*` minimizes `G`, and strictly so against every `q ≥ 0` with `F(q) ≠ F(q*)`. -/
lemma nv_argmin (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (co a : ℝ) (hco : 0 < co) (ha : 0 ≤ a) (qs : ℝ) (hqs0 : 0 ≤ qs)
    (hqs : cdf μ qs = a / (a + co)) :
    (∀ y, nvCost μ co a qs ≤ nvCost μ co a y) ∧
    (∀ q, 0 ≤ q → cdf μ q ≠ a / (a + co) → nvCost μ co a qs < nvCost μ co a q) := by
  have hpos : 0 < a + co := by linarith
  have hh : (co + a) * cdf μ qs - a = 0 := by
    rw [hqs]; field_simp; ring
  have ht1 : a / (a + co) < 1 := by rw [div_lt_one hpos]; linarith
  have sg := nv_subgrad μ hD.integrable co a hco.le ha
  refine ⟨fun y => by have := sg qs y; rw [hh, mul_zero] at this; linarith, ?_⟩
  intro q hq0 hne
  set m := (q + qs) / 2
  have hm0 : 0 ≤ m := by positivity
  have h2 := sg qs m
  rw [hh, mul_zero] at h2
  have h3 := sg m q
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `F(q) < t`, so `q < q*` and `F(m) < t`
    have hqlt : q < qs := by
      by_contra h; rw [not_lt] at h
      have := monotone_cdf μ h; linarith
    have hFm : cdf μ m < cdf μ qs := by
      have hle : cdf μ m ≤ cdf μ qs := monotone_cdf μ (by simp only [m]; linarith)
      exact hD.strictMonoOn_cdf ⟨hm0, by linarith⟩ ⟨hqs0, by linarith⟩
        (by simp only [m]; linarith)
    have : 0 < (q - m) * ((co + a) * cdf μ m - a) := by
      apply mul_pos_of_neg_of_neg
      · simp only [m]; linarith
      · have : (co + a) * cdf μ m < (co + a) * cdf μ qs :=
          mul_lt_mul_of_pos_left hFm (by linarith)
        linarith
    linarith
  · have hqgt : qs < q := by
      by_contra h; rw [not_lt] at h
      have := monotone_cdf μ h; linarith
    have hFm : cdf μ qs < cdf μ m := by
      by_cases h1 : cdf μ m < 1
      · exact hD.strictMonoOn_cdf ⟨hqs0, by linarith⟩ ⟨hm0, h1⟩ (by simp only [m]; linarith)
      · rw [not_lt] at h1; linarith
    have : 0 < (q - m) * ((co + a) * cdf μ m - a) := by
      apply mul_pos
      · simp only [m]; linarith
      · have : (co + a) * cdf μ qs < (co + a) * cdf μ m :=
          mul_lt_mul_of_pos_left hFm (by linarith)
        linarith
    linarith

lemma pos_int (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (a : ℝ) :
    Integrable (fun x : ℝ => max (a - x) 0) μ ∧ Integrable (fun x : ℝ => max (x - a) 0) μ :=
  ⟨((integrable_const a).sub hint).pos_part, (hint.sub (integrable_const a)).pos_part⟩

lemma nvCost_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (a b q : ℝ) :
    nvCost μ a b q = a * ∫ x, max (q - x) 0 ∂μ + b * ∫ x, max (x - q) 0 ∂μ := by
  unfold nvCost
  rw [integral_add ((pos_int μ hint q).1.const_mul a) ((pos_int μ hint q).2.const_mul b),
    integral_const_mul, integral_const_mul]

lemma pos_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (c : ℝ) :
    ∫ x, max (c - x) 0 ∂μ - ∫ x, max (x - c) 0 ∂μ = c - ∫ x, x ∂μ := by
  rw [← integral_sub (pos_int μ hint c).1 (pos_int μ hint c).2]
  have : (fun x : ℝ => max (c - x) 0 - max (x - c) 0) = fun x => c - x := by
    funext x
    rcases le_total x c with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [this, integral_sub (integrable_const c) hint, integral_const]
  simp

lemma ship_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (c q : ℝ) (hcq : c ≤ q) :
    ∫ x, max (min q x - c) 0 ∂μ = ∫ x, max (x - c) 0 ∂μ - ∫ x, max (x - q) 0 ∂μ := by
  rw [← integral_sub (pos_int μ hint c).2 (pos_int μ hint q).2]
  congr 1; funext x
  rcases le_total x q with h | h
  · rw [min_eq_right h, max_eq_right (a := x - q) (by linarith)]; ring
  · rw [min_eq_left h, max_eq_left (a := q - c) (by linarith),
      max_eq_left (a := x - c) (by linarith), max_eq_left (a := x - q) (by linarith)]; ring

lemma ship_ge (μ : Measure ℝ) (c q : ℝ) (hqc : q ≤ c) :
    ∫ x, max (min q x - c) 0 ∂μ = 0 := by
  have : (fun x : ℝ => max (min q x - c) 0) = fun _ => 0 := by
    funext x; exact max_eq_right (by linarith [min_le_left q x])
  rw [this, integral_zero]

/-- On `{c ≤ q}`: `H(c, q) = N₁(q) + N₂(c) + u E[D]`. -/
lemma total_le (P : Params) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (c q : ℝ) (hcq : c ≤ q) :
    totalCost P μ c q = nvCost μ P.co (P.cu - P.uE) q + nvCost μ P.u (P.uE - P.u) c
      + P.u * ∫ x, x ∂μ := by
  have h1 := pos_sub μ hint c
  unfold totalCost
  rw [ship_le μ hint c q hcq, ← nvCost, nvCost_eq μ hint, nvCost_eq μ hint, nvCost_eq μ hint]
  linear_combination (-P.u) * h1

/-- On `{q ≤ c}`: `H(c, q) = G(q) + u c`. -/
lemma total_ge (P : Params) (μ : Measure ℝ) (c q : ℝ) (hqc : q ≤ c) :
    totalCost P μ c q = nvCost μ P.co P.cu q + P.u * c := by
  unfold totalCost; rw [ship_ge μ c q hqc, ← nvCost]; ring

lemma chain_eq (P : Params) (μ : Measure ℝ) (c q : ℝ) :
    chainProfit P μ c q = (∫ x, x ∂μ) * (P.p - P.cProc) - totalCost P μ c q := by
  unfold chainProfit totalCost; ring

/-- Moving `c` down to `q` never raises the cost, and strictly lowers it when `c > q`. -/
lemma total_diag (P : Params) (μ : Measure ℝ) (c q : ℝ) (hqc : q ≤ c) :
    totalCost P μ q q + P.u * (c - q) = totalCost P μ c q := by
  rw [total_ge P μ c q hqc, total_ge P μ q q le_rfl]; ring

/-- On the diagonal: `H(q, q) = N_{c_o + u, c_u − u}(q) + u E[D]`. -/
lemma total_diag_nv (P : Params) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (q : ℝ) :
    totalCost P μ q q = nvCost μ (P.co + P.u) (P.cu - P.u) q + P.u * ∫ x, x ∂μ := by
  have h1 := pos_sub μ hint q
  rw [total_ge P μ q q le_rfl, nvCost_eq μ hint, nvCost_eq μ hint]
  linear_combination (-P.u) * h1

lemma firstBest_iff (P : Params) (μ : Measure ℝ) (c q : ℝ) :
    FirstBest P μ c q ↔ 0 ≤ c ∧ 0 ≤ q ∧
      ∀ c' q' : ℝ, 0 ≤ c' → 0 ≤ q' → totalCost P μ c q ≤ totalCost P μ c' q' := by
  unfold FirstBest
  simp only [chain_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun c' q' a b => by linarith [h3 c' q' a b]⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun c' q' a b => by linarith [h3 c' q' a b]⟩

/-- It suffices to beat every pair with `c' ≤ q'`. -/
lemma firstBest_of (P : Params) (hSh : P.Shipping) (μ : Measure ℝ) (c q : ℝ) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (h : ∀ c' q' : ℝ, 0 ≤ c' → c' ≤ q' → totalCost P μ c q ≤ totalCost P μ c' q') :
    FirstBest P μ c q := by
  rw [firstBest_iff]
  refine ⟨hc, hq, fun c' q' hc' hq' => ?_⟩
  rcases le_total c' q' with h' | h'
  · exact h c' q' hc' h'
  · have := total_diag P μ c' q' h'
    have := h q' q' hq' le_rfl
    nlinarith [hSh.u_pos]

lemma firstBest_le (P : Params) (hSh : P.Shipping) (μ : Measure ℝ) (c q : ℝ) (h : FirstBest P μ c q) : c ≤ q := by
  rw [firstBest_iff] at h
  by_contra hlt; rw [not_le] at hlt
  have := total_diag P μ c q hlt.le
  have := h.2.2 q q h.2.1 h.2.1
  nlinarith [hSh.u_pos]

lemma cdf_inj (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : cdf μ x = cdf μ y) (h1 : cdf μ x < 1) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · have := hD.strictMonoOn_cdf ⟨hx, h1⟩ ⟨hy, h ▸ h1⟩ hl; linarith
  · exact he
  · have := hD.strictMonoOn_cdf ⟨hy, h ▸ h1⟩ ⟨hx, h1⟩ hg; linarith

end ShippingContracts.ThmFour

open ShippingContracts ShippingContracts.ThmFour in
theorem sc_theorem_4 (P : Params) (hPr : P.Prices) (hSh : P.Shipping) (hSC : P.uE ≤ P.cu)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) :
    (∃ cap q : ℝ, FirstBest P μ cap q) ∧
    (CaseA P → ∀ cap q : ℝ, FirstBest P μ cap q ↔
        (0 ≤ cap ∧ cdf μ cap = (P.uE - P.u) / P.uE ∧
          0 ≤ q ∧ cdf μ q = (P.cu - P.uE) / (P.co + (P.cu - P.uE)))) ∧
    (¬ CaseA P → ∀ cap q : ℝ, FirstBest P μ cap q ↔
        (cap = q ∧ 0 ≤ q ∧ cdf μ q = (P.cu - P.u) / (P.co + P.cu))) := by
  have hco : 0 < P.co := by have := hPr.s_lt_cProc; unfold Params.co; linarith
  have hu := hSh.u_pos
  have huu := hSh.u_le_uE
  have hint := hD.integrable
  have hue : 0 < P.uE := by linarith
  -- targets in the `a / (a + c_o)` form of `nv_argmin`
  have tc : (P.uE - P.u) / P.uE = (P.uE - P.u) / ((P.uE - P.u) + P.u) := by ring_nf
  have tq : (P.cu - P.uE) / (P.co + (P.cu - P.uE)) =
      (P.cu - P.uE) / ((P.cu - P.uE) + P.co) := by ring_nf
  have td : (P.cu - P.u) / (P.co + P.cu) = (P.cu - P.u) / ((P.cu - P.u) + (P.co + P.u)) := by
    ring_nf
  have tc1 : (P.uE - P.u) / P.uE < 1 := by rw [div_lt_one hue]; linarith
  have tq1 : (P.cu - P.uE) / (P.co + (P.cu - P.uE)) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have td1 : (P.cu - P.u) / (P.co + P.cu) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨c0, hc0, hFc0⟩ := exists_quantile μ hD _ (div_nonneg (by linarith) hue.le) tc1
  obtain ⟨q2, hq2, hFq2⟩ := exists_quantile μ hD _
    (div_nonneg (by linarith) (by linarith)) tq1
  obtain ⟨qd, hqd, hFqd⟩ := exists_quantile μ hD _
    (div_nonneg (by linarith) (by linarith)) td1
  have A1 := nv_argmin μ hD P.co (P.cu - P.uE) hco (by linarith)
  have A2 := nv_argmin μ hD P.u (P.uE - P.u) hu (by linarith)
  -- case a: the two fractiles are ordered
  have htgt : CaseA P →
      (P.uE - P.u) / P.uE < (P.cu - P.uE) / (P.co + (P.cu - P.uE)) := by
    intro hA
    rw [div_lt_div_iff₀ hue (by linarith)]
    unfold CaseA at hA; nlinarith
  have caseA_lt : CaseA P → c0 < q2 := by
    intro hA
    have hlt : cdf μ c0 < cdf μ q2 := by rw [hFc0, hFq2]; exact htgt hA
    by_contra h; rw [not_lt] at h; have := monotone_cdf μ h; linarith
  have caseA_iff : CaseA P → ∀ cap q : ℝ, FirstBest P μ cap q ↔
      (0 ≤ cap ∧ cdf μ cap = (P.uE - P.u) / P.uE ∧
        0 ≤ q ∧ cdf μ q = (P.cu - P.uE) / (P.co + (P.cu - P.uE))) := by
    intro hA c q
    have hlt := caseA_lt hA
    constructor
    · intro h
      have hcq := firstBest_le P hSh μ c q h
      rw [firstBest_iff] at h
      obtain ⟨hc, hq, hmin⟩ := h
      have hm := hmin c0 q2 hc0 hq2
      rw [total_le P μ hint c q hcq, total_le P μ hint c0 q2 hlt.le] at hm
      have m1 := (A1 q2 hq2 (by rw [hFq2, tq])).1 q
      have m2 := (A2 c0 hc0 (by rw [hFc0, tc])).1 c
      refine ⟨hc, ?_, hq, ?_⟩
      · by_contra hne
        have := (A2 c0 hc0 (by rw [hFc0, tc])).2 c hc (by rwa [← tc]); linarith
      · by_contra hne
        have := (A1 q2 hq2 (by rw [hFq2, tq])).2 q hq (by rwa [← tq]); linarith
    · rintro ⟨hc, hFc, hq, hFq⟩
      have hcq : c ≤ q := by
        by_contra h; rw [not_le] at h; have := monotone_cdf μ h.le
        rw [hFc, hFq] at this; linarith [htgt hA]
      refine firstBest_of P hSh μ c q hc hq (fun c' q' hc' hcq' => ?_)
      rw [total_le P μ hint c q hcq, total_le P μ hint c' q' hcq']
      have m1 := (A1 q hq (by rw [hFq, tq])).1 q'
      have m2 := (A2 c hc (by rw [hFc, tc])).1 c'
      linarith
  have caseB_iff : ¬ CaseA P → ∀ cap q : ℝ, FirstBest P μ cap q ↔
      (cap = q ∧ 0 ≤ q ∧ cdf μ q = (P.cu - P.u) / (P.co + P.cu)) := by
    intro hB
    unfold CaseA at hB; rw [not_lt] at hB
    have hcc : P.co + P.cu ≠ 0 := (by linarith : 0 < P.co + P.cu).ne'
    set g1 := (P.co + (P.cu - P.uE)) * cdf μ qd - (P.cu - P.uE) with hg1
    have hg2 : (P.u + (P.uE - P.u)) * cdf μ qd - (P.uE - P.u) = -g1 := by
      rw [hg1, hFqd]; field_simp; ring
    have hg1nn : 0 ≤ g1 := by
      have : g1 * (P.co + P.cu) = P.co * (P.uE - P.u) - P.u * (P.cu - P.uE) := by
        rw [hg1, hFqd]; field_simp; ring
      by_contra h; rw [not_le] at h
      have : g1 * (P.co + P.cu) < 0 := mul_neg_of_neg_of_pos h (by linarith)
      linarith
    -- `H(c, q) − H(q_d, q_d) ≥ g₁ (q − c)` on `{c ≤ q}`
    have lb : ∀ c q : ℝ, c ≤ q →
        nvCost μ P.co (P.cu - P.uE) qd - nvCost μ P.co (P.cu - P.uE) q
          + (nvCost μ P.u (P.uE - P.u) qd - nvCost μ P.u (P.uE - P.u) c) + g1 * (q - c) ≤ 0
          ∧ totalCost P μ qd qd + g1 * (q - c) ≤ totalCost P μ c q := by
      intro c q hcq
      have s1 := nv_subgrad μ hint P.co (P.cu - P.uE) hco.le (by linarith) qd q
      have s2 := nv_subgrad μ hint P.u (P.uE - P.u) hu.le (by linarith) qd c
      rw [hg2] at s2
      rw [total_le P μ hint c q hcq, total_le P μ hint qd qd le_rfl]
      constructor <;> nlinarith
    have hD1 := (nv_argmin μ hD (P.co + P.u) (P.cu - P.u) (by linarith) (by linarith))
    intro c q
    constructor
    · intro h
      have hcq := firstBest_le P hSh μ c q h
      rw [firstBest_iff] at h
      obtain ⟨hc, hq, hmin⟩ := h
      have hm := hmin qd qd hqd hqd
      have hl := lb c q hcq
      rcases hg1nn.lt_or_eq with hpos | hzero
      · have hqc : q = c := by
          by_contra hne
          have : 0 < g1 * (q - c) := mul_pos hpos (lt_of_le_of_ne (by linarith) (Ne.symm
            (fun h => hne (by linarith))))
          linarith [hl.2]
        subst hqc
        refine ⟨rfl, hq, ?_⟩
        by_contra hne
        have := (hD1 qd hqd (by rw [hFqd, td])).2 q hq (by rwa [← td])
        rw [total_diag_nv P μ hint, total_diag_nv P μ hint] at hm
        linarith
      · -- `g₁ = 0`: both newsvendor pieces are at their minima, so `F(c) = F(q) = F(q_d)`
        have e1 : cdf μ qd = (P.cu - P.uE) / ((P.cu - P.uE) + P.co) := by
          rw [eq_div_iff (by linarith)]; linarith
        have e2 : cdf μ qd = (P.uE - P.u) / ((P.uE - P.u) + P.u) := by
          rw [eq_div_iff (by linarith)]; linarith [hg2]
        have m1 := (A1 qd hqd e1)
        have m2 := (A2 qd hqd e2)
        rw [total_le P μ hint c q hcq, total_le P μ hint qd qd le_rfl] at hm
        have fq : cdf μ q = cdf μ qd := by
          by_contra hne; rw [e1] at hne
          have := m1.2 q hq hne; linarith [m2.1 c]
        have fc : cdf μ c = cdf μ qd := by
          by_contra hne; rw [e2] at hne
          have := m2.2 c hc hne; linarith [m1.1 q]
        have h1 : cdf μ qd < 1 := by rw [hFqd]; exact td1
        have hcq' := cdf_inj μ hD c qd hc hqd fc (by rw [fc]; exact h1)
        have hqq' := cdf_inj μ hD q qd hq hqd fq (by rw [fq]; exact h1)
        exact ⟨by rw [hcq', hqq'], hq, by rw [fq, hFqd]⟩
    · rintro ⟨hcq, hq, hFq⟩
      rw [hcq]
      have hqd_eq := cdf_inj μ hD q qd hq hqd (by rw [hFq, hFqd]) (by rw [hFq]; exact td1)
      refine firstBest_of P hSh μ q q hq hq (fun c' q' _ hcq' => ?_)
      have := (lb c' q' hcq').2
      rw [hqd_eq]
      nlinarith
  refine ⟨?_, caseA_iff, ?_⟩
  · by_cases hA : CaseA P
    · exact ⟨c0, q2, (caseA_iff hA c0 q2).2 ⟨hc0, hFc0, hq2, hFq2⟩⟩
    · exact ⟨qd, qd, (caseB_iff hA qd qd).2 ⟨rfl, hqd, hFqd⟩⟩
  · exact caseB_iff

namespace ShippingContracts.ThmSeven

lemma frac_inj (co a b : ℝ) (hco : 0 < co) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a / (a + co) = b / (b + co)) : a = b := by
  rw [div_eq_div_iff (by linarith) (by linarith)] at h
  have : (a - b) * co = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · linarith

lemma fb_eq (co cu u : ℝ) (hco : 0 < co) (hu : 0 < u) :
    (cu - (co + cu) / (co + u) * u) / ((cu - (co + cu) / (co + u) * u) + co)
      = (cu - u) / (co + cu) := by
  have hcou : 0 < co + u := by linarith
  have h1 : cu - (co + cu) / (co + u) * u = co * (cu - u) / (co + u) := by
    field_simp; ring
  have h2 : co * (cu - u) / (co + u) + co = co * (co + cu) / (co + u) := by
    field_simp; ring
  rw [h1, h2, div_div_div_cancel_right₀ hcou.ne', mul_div_mul_left _ _ hco.ne']

end ShippingContracts.ThmSeven

open ShippingContracts ShippingContracts.ThmSeven ShippingContracts.ThmFour in
theorem sc_theorem_7 (P : Params) (hPr : P.Prices) (hSh : P.Shipping) (hSC : P.uE ≤ P.cu)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (κ : Contract) (hκ : Feasible P κ) (hflat : κ.po = 0 ∨ κ.pu = 0) :
    (CaseA P → (Coordinates P μ κ ↔ κ.nu = P.uE)) ∧
    (¬ CaseA P → ((Coordinates P μ κ ↔ κ.nu = (P.co + P.cu) / (P.co + P.u) * P.u) ∧
      (P.co + P.cu) / (P.co + P.u) * P.u ≤ P.uE)) := by
  have hco : 0 < P.co := by have := hPr.s_lt_cProc; unfold Params.co; linarith
  have hcu : 0 < P.cu := by have := hPr.cProc_lt_p; unfold Params.cu; linarith
  have hu := hSh.u_pos
  have huE := hSh.u_le_uE
  have hνcu : κ.nu ≤ P.cu := by obtain ⟨-, h1, h2, -⟩ := hκ; linarith
  obtain ⟨⟨c0, hc0, hFc0⟩, hship⟩ := sc_proposition_3 P hSh μ hD
  obtain ⟨⟨q0, hq0, hFq0⟩, hflatBR⟩ := sc_eq_3_4 P hPr μ hD κ.nu hνcu
  obtain ⟨h21, h22, -⟩ := sc_theorem_2 P hPr μ hD κ hκ hflat
  obtain ⟨-, hA, hB⟩ := sc_theorem_4 P hPr hSh hSC μ hD
  -- the seller's inventories under `κ`
  have hsel : ∀ r q, SellerBR P μ κ r q →
      0 ≤ q ∧ cdf μ q = (P.cu - κ.nu) / ((P.cu - κ.nu) + P.co) := fun r q h =>
    ((hflatBR r q).1 (h21 r q h)).2
  obtain ⟨r0, hr0⟩ := h22 0 q0 ((hflatBR 0 q0).2 ⟨le_rfl, hq0, hFq0⟩)
  -- the shipper's capacity at `q0`
  have hcap : ∃ cap, ShipperBR P μ κ r0 q0 cap := by
    rcases le_or_gt c0 q0 with h | h
    · exact ⟨c0, (hship κ r0 q0 c0 hq0 hc0 hFc0 c0).2 (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨q0, (hship κ r0 q0 c0 hq0 hc0 hFc0 q0).2 (Or.inr ⟨h, rfl⟩)⟩
  obtain ⟨cap0, hcap0⟩ := hcap
  have hex : ∃ r q cap : ℝ, SellerBR P μ κ r q ∧ ShipperBR P μ κ r q cap :=
    ⟨r0, q0, cap0, hr0, hcap0⟩
  have huE0 : 0 < P.uE := lt_of_lt_of_le hu huE
  refine ⟨fun hcase => ⟨fun hC => ?_, fun hν => ⟨hex, fun r q cap hs hc => ?_⟩⟩, fun hcase => ⟨⟨fun hC => ?_, fun hν => ⟨hex, fun r q cap hs hc => ?_⟩⟩, ?_⟩⟩
  · -- case a, coordination forces `ν = u'`
    obtain ⟨-, -, -, hF⟩ := (hA hcase cap0 q0).1 (hC.2 r0 q0 cap0 hr0 hcap0)
    have hcuE : 0 ≤ P.cu - P.uE := by linarith
    rw [hFq0, add_comm P.co] at hF
    have := frac_inj P.co _ _ hco (by linarith) hcuE hF
    linarith
  · -- case a, `ν = u'` coordinates
    obtain ⟨hq, hFq⟩ := hsel r q hs
    rw [hν] at hFq
    unfold CaseA at hcase
    have hpos : 0 < P.cu - P.uE := by
      by_contra hn
      nlinarith [mul_nonneg hco.le (sub_nonneg.2 huE)]
    have hlt : cdf μ c0 < cdf μ q := by
      rw [hFc0, hFq, div_lt_div_iff₀ huE0 (by linarith)]
      nlinarith
    rcases (hship κ r q c0 hq hc0 hFc0 cap).1 hc with ⟨-, rfl⟩ | ⟨hqc, -⟩
    · exact (hA (by unfold CaseA; exact hcase) cap q).2
        ⟨hc0, hFc0, hq, by rw [hFq, add_comm P.co]⟩
    · exact absurd ((cdf μ).mono hqc.le) (not_le.2 hlt)
  · -- case b, coordination forces `ν = ν_b`
    obtain ⟨-, -, hF⟩ := (hB hcase cap0 q0).1 (hC.2 r0 q0 cap0 hr0 hcap0)
    rw [hFq0] at hF
    have hcou : 0 < P.co + P.u := by linarith
    have hb : (P.co + P.cu) / (P.co + P.u) * P.u ≤ P.cu := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hcou]; nlinarith
    have hfb := fb_eq P.co P.cu P.u hco hu
    rw [← hfb] at hF
    have := frac_inj P.co _ _ hco (by linarith) (by linarith) hF
    linarith
  · -- case b, `ν = ν_b` coordinates
    obtain ⟨hq, hFq⟩ := hsel r q hs
    have hcou : 0 < P.co + P.u := by linarith
    have hfb := fb_eq P.co P.cu P.u hco hu
    rw [hν, hfb] at hFq
    unfold CaseA at hcase
    have hge : cdf μ q ≤ cdf μ c0 := by
      rw [hFc0, hFq, div_le_div_iff₀ (by linarith) huE0]
      nlinarith
    have hlt1 : cdf μ q < 1 := by
      rw [hFq, div_lt_one (by linarith)]; linarith
    have hcq : cap = q := by
      rcases (hship κ r q c0 hq hc0 hFc0 cap).1 hc with ⟨hle, rfl⟩ | ⟨-, rfl⟩
      · exact cdf_inj μ hD _ _ hc0 hq (le_antisymm ((cdf μ).mono hle) hge)
          (lt_of_le_of_lt ((cdf μ).mono hle) hlt1)
      · rfl
    exact (hB (by unfold CaseA; exact hcase) cap q).2 ⟨hcq, hq, hFq⟩
  · -- `ν_b ≤ u'` in case b
    unfold CaseA at hcase
    have hcou : 0 < P.co + P.u := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hcou]
    nlinarith

namespace ShippingContracts.ThmEight

lemma min_eq (q x : ℝ) : min q x = x - max (x - q) 0 := by
  rcases le_total x q with h | h
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring

lemma min_int (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (q : ℝ) : Integrable (fun x : ℝ => min q x) μ := by
  have : (fun x : ℝ => min q x) = fun x => x - max (x - q) 0 := funext (min_eq q)
  rw [this]; exact hint.sub (ThmFour.pos_int μ hint q).2

lemma int_max_right (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (q : ℝ) :
    ∫ x, max (x - q) 0 ∂μ = (∫ x, x ∂μ) - ∫ x, min q x ∂μ := by
  have : (fun x : ℝ => max (x - q) 0) = fun x => x - min q x := by
    funext x; rw [min_eq]; ring
  rw [this, integral_sub hint (min_int μ hint q)]

lemma int_max_left (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (q : ℝ) :
    ∫ x, max (q - x) 0 ∂μ = q - ∫ x, min q x ∂μ := by
  have h := ThmFour.pos_sub μ hint q
  rw [int_max_right μ hint q] at h
  linarith

lemma cdf_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) (x : ℝ) (hx : 0 < x) :
    0 < cdf μ x := by
  by_cases h1 : cdf μ x < 1
  · have := hD.strictMonoOn_cdf ⟨le_rfl, by rw [ThmFour.cdf_zero μ hD]; norm_num⟩ ⟨hx.le, h1⟩ hx
    rwa [ThmFour.cdf_zero μ hD] at this
  · linarith

lemma pos_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) (q : ℝ) (hq : 0 ≤ q) :
    0 < q ↔ 0 < cdf μ q := by
  refine ⟨cdf_pos μ hD q, fun h => ?_⟩
  rcases hq.lt_or_eq with h' | h'
  · exact h'
  · rw [← h', ThmFour.cdf_zero μ hD] at h; exact absurd h (lt_irrefl 0)

/-- `E[min(q, D)] − q (1 − F(q)) = E[D 1{D ≤ q}]` is `≥ 0`, and `> 0` exactly when `q > 0`. -/
lemma gap (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) (q : ℝ) (hq : 0 ≤ q) :
    0 ≤ (∫ x, min q x ∂μ) - q * (1 - cdf μ q) ∧
      (0 < (∫ x, min q x ∂μ) - q * (1 - cdf μ q) ↔ 0 < q) := by
  set ind : ℝ → ℝ → ℝ := fun a => (Set.Iic a).indicator (fun _ => (1 : ℝ)) with hind
  have hiint : ∀ a, Integrable (ind a) μ := fun a =>
    (integrable_const (1:ℝ)).indicator measurableSet_Iic
  have hiv : ∀ a, ∫ x, ind a x ∂μ = cdf μ a := by
    intro a
    simp only [hind]
    rw [integral_indicator_const _ measurableSet_Iic, cdf_eq_real]; simp
  have hgint : Integrable (fun x => min q x - q + q * ind q x) μ :=
    ((min_int μ hD.integrable q).sub (integrable_const q)).add ((hiint q).const_mul q)
  have hcalc : ∫ x, (min q x - q + q * ind q x) ∂μ = (∫ x, min q x ∂μ) - q * (1 - cdf μ q) := by
    have hi1 : Integrable (fun x => min q x - q) μ :=
      (min_int μ hD.integrable q).sub (integrable_const q)
    rw [integral_add hi1 ((hiint q).const_mul q),
      integral_sub (min_int μ hD.integrable q) (integrable_const q), integral_const_mul, hiv]
    simp; ring
  have hpt : ∀ x, 0 ≤ x → min q x - q + q * ind q x = if x ≤ q then x else 0 := by
    intro x hx
    simp only [hind]
    split_ifs with h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), min_eq_right h]; ring
    · rw [Set.indicator_of_notMem (by simpa using h), min_eq_left (by linarith)]; ring
  have hnn : 0 ≤ (∫ x, min q x ∂μ) - q * (1 - cdf μ q) := by
    rw [← hcalc]
    apply integral_nonneg_of_ae
    filter_upwards [hD.nonneg] with x hx
    rw [hpt x hx]; split_ifs <;> simp [hx]
  refine ⟨hnn, ⟨fun h => ?_, fun hq0 => ?_⟩⟩
  · rcases hq.lt_or_eq with h' | h'
    · exact h'
    · subst h'
      have : (∫ x, min (0:ℝ) x ∂μ) ≤ 0 :=
        integral_nonpos (fun x => min_le_left _ _)
      rw [zero_mul, sub_zero] at h; linarith
  · -- pick `0 < ε < q` with `F(ε) < F(q)`
    have hFq := cdf_pos μ hD q hq0
    have ht : Filter.Tendsto (cdf μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have := (hD.continuous_cdf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [ThmFour.cdf_zero μ hD] at this
    obtain ⟨ε, hε1, hε2⟩ := ((ht.eventually (Iio_mem_nhds hFq)).and
      (Ioo_mem_nhdsGT hq0)).exists
    have hε1 : cdf μ ε < cdf μ q := hε1
    obtain ⟨hε0, hεq⟩ := hε2
    have hlow : ∫ x, ε * (ind q x - ind ε x) ∂μ = ε * (cdf μ q - cdf μ ε) := by
      rw [integral_const_mul, integral_sub (hiint q) (hiint ε), hiv, hiv]
    have hle : ε * (cdf μ q - cdf μ ε) ≤ (∫ x, min q x ∂μ) - q * (1 - cdf μ q) := by
      rw [← hcalc, ← hlow]
      apply integral_mono_ae (((hiint q).sub (hiint ε)).const_mul ε) hgint
      filter_upwards [hD.nonneg] with x hx
      rw [hpt x hx]
      simp only [hind, Pi.sub_apply]
      by_cases h1 : x ≤ ε
      · rw [Set.indicator_of_mem (Set.mem_Iic.2 (h1.trans hεq.le)),
          Set.indicator_of_mem (Set.mem_Iic.2 h1), if_pos (h1.trans hεq.le)]; simp [hx]
      · rw [Set.indicator_of_notMem (s := Set.Iic ε) (by simpa using h1)]
        by_cases h2 : x ≤ q
        · rw [Set.indicator_of_mem (Set.mem_Iic.2 h2), if_pos h2]; push Not at h1; linarith
        · rw [Set.indicator_of_notMem (s := Set.Iic q) (by simpa using h2), if_neg h2]; simp
    have : 0 < ε * (cdf μ q - cdf μ ε) := mul_pos hε0 (by linarith)
    linarith

lemma seller_flat (P : Params) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (ν r q : ℝ) :
    sellerProfit P μ ⟨ν, 0, 0⟩ r q = (P.cu - ν + P.co) * (∫ x, min q x ∂μ) - P.co * q := by
  rw [EqThreeFour.sellerProfit_flat]
  change _ - ThmFour.nvCost μ P.co (P.cu - ν) q = _
  rw [ThmFour.nvCost_eq μ hint, int_max_left μ hint,
    int_max_right μ hint]
  unfold Params.cu; ring

lemma shipper_flat (P : Params) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (ν r q cap : ℝ) (hcq : cap ≤ q) :
    shipperProfit P μ ⟨ν, 0, 0⟩ r q cap =
      (ν - P.uE) * (∫ x, min q x ∂μ) + P.uE * (∫ x, min cap x ∂μ) - P.u * cap := by
  have h : (fun x : ℝ => max (min q x - cap) 0) = fun x => min q x - min cap x := by
    funext x
    rcases le_total x cap with h1 | h1
    · rw [min_eq_right (h1.trans hcq), min_eq_right h1, max_eq_right (by linarith)]; ring
    · rw [min_eq_left h1, max_eq_left (by linarith [le_min hcq h1])]
  simp only [shipperProfit, zero_mul, add_zero, integral_zero]
  rw [h, integral_sub (min_int μ hint q) (min_int μ hint cap)]
  ring

end ShippingContracts.ThmEight

open ShippingContracts ShippingContracts.ThmEight in
theorem solution (P : Params) (hPr : P.Prices) (hSh : P.Shipping) (hSC : P.uE ≤ P.cu)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) :
    (Feasible P ⟨nuC P, 0, 0⟩ ∧ Coordinates P μ ⟨nuC P, 0, 0⟩) ∧
    ∀ κ : Contract, Feasible P κ → (κ.po = 0 ∨ κ.pu = 0) → Coordinates P μ κ →
      ∀ r q cap : ℝ, SellerBR P μ κ r q → ShipperBR P μ κ r q cap →
        (0 ≤ shipperProfit P μ κ r q cap ∧
          (0 < shipperProfit P μ κ r q cap ↔ P.u < P.uE)) ∧
        (0 ≤ sellerProfit P μ κ r q ∧ (0 < sellerProfit P μ κ r q ↔ P.u < P.cu)) := by
  have hco : 0 < P.co := by have := hPr.s_lt_cProc; unfold Params.co; linarith
  have hu := hSh.u_pos
  have huE := hSh.u_le_uE
  have huE0 : 0 < P.uE := lt_of_lt_of_le hu huE
  have hcou : 0 < P.co + P.u := by linarith
  obtain ⟨-, hA4, hB4⟩ := sc_theorem_4 P hPr hSh hSC μ hD
  refine ⟨?_, ?_⟩
  · -- clause 1
    have hfeas : Feasible P ⟨nuC P, 0, 0⟩ := by
      unfold Feasible nuC
      split_ifs with h
      · simp only [le_refl, sub_nonneg, true_and]; exact ⟨huE, hSC, huE0.le⟩
      · have h1 : P.u ≤ (P.co + P.cu) / (P.co + P.u) * P.u := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hcou]; nlinarith
        have h2 : (P.co + P.cu) / (P.co + P.u) * P.u ≤ P.cu := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hcou]; nlinarith
        simp only [le_refl, true_and, sub_nonneg]
        exact ⟨h1, h2, by linarith⟩
    refine ⟨hfeas, ?_⟩
    have t7 := sc_theorem_7 P hPr hSh hSC μ hD ⟨nuC P, 0, 0⟩ hfeas (Or.inl rfl)
    by_cases hA : CaseA P
    · refine ((t7.1 hA).2 ?_)
      show nuC P = P.uE
      unfold nuC; rw [if_pos (show P.co * (P.uE - P.u) < P.u * (P.cu - P.uE) from hA)]
    · refine ((t7.2 hA).1.2 ?_)
      show nuC P = _
      unfold nuC; rw [if_neg (show ¬ (P.co * (P.uE - P.u) < P.u * (P.cu - P.uE)) from hA)]
  · -- clause 2
    intro κ hκ hflat hC r q cap hs hc
    have hνcu : κ.nu ≤ P.cu := by obtain ⟨-, h1, h2, -⟩ := hκ; linarith
    have hνu : P.u ≤ κ.nu := hκ.1
    obtain ⟨h21, -, h23⟩ := sc_theorem_2 P hPr μ hD κ hκ hflat
    obtain ⟨-, hflatBR⟩ := sc_eq_3_4 P hPr μ hD κ.nu hνcu
    obtain ⟨-, hq, hFq⟩ := (hflatBR r q).1 (h21 r q hs)
    obtain ⟨hship_eq, hsell_eq⟩ := h23 r q hs
    have hFB := hC.2 r q cap hs hc
    have hcq : cap ≤ q := ThmFour.firstBest_le P hSh μ cap q hFB
    have t7 := sc_theorem_7 P hPr hSh hSC μ hD κ hκ hflat
    rw [hship_eq cap, hsell_eq, seller_flat P μ hD.integrable,
      shipper_flat P μ hD.integrable _ _ _ _ hcq]
    have hA0 : 0 < P.cu - κ.nu + P.co := by linarith
    -- seller's profit is `(c_u − ν + c_o) · gap(q)`
    have hcoeq : P.co = (P.cu - κ.nu + P.co) * (1 - cdf μ q) := by
      rw [hFq]; field_simp; ring
    have hS : (P.cu - κ.nu + P.co) * (∫ x, min q x ∂μ) - P.co * q =
        (P.cu - κ.nu + P.co) * ((∫ x, min q x ∂μ) - q * (1 - cdf μ q)) := by
      linear_combination (-q) * hcoeq
    obtain ⟨gq0, gqp⟩ := gap μ hD q hq
    have hsell : 0 ≤ (P.cu - κ.nu + P.co) * (∫ x, min q x ∂μ) - P.co * q ∧
        (0 < (P.cu - κ.nu + P.co) * (∫ x, min q x ∂μ) - P.co * q ↔ 0 < cdf μ q) := by
      rw [hS, ← pos_iff μ hD q hq, ← gqp]
      exact ⟨mul_nonneg hA0.le gq0, ⟨fun h => pos_of_mul_pos_right h hA0.le,
        fun h => mul_pos hA0 h⟩⟩
    by_cases hA : CaseA P
    · have hν : κ.nu = P.uE := (t7.1 hA).1 hC
      obtain ⟨hcap0, hFcap, -, hFq4⟩ := (hA4 hA cap q).1 hFB
      unfold CaseA at hA
      have hpos : 0 < P.cu - P.uE := by
        by_contra hn
        nlinarith [mul_nonneg hco.le (sub_nonneg.2 huE)]
      have hueq : P.u = P.uE * (1 - cdf μ cap) := by
        rw [hFcap]; field_simp; ring
      have hT : (κ.nu - P.uE) * (∫ x, min q x ∂μ) + P.uE * (∫ x, min cap x ∂μ) - P.u * cap =
          P.uE * ((∫ x, min cap x ∂μ) - cap * (1 - cdf μ cap)) := by
        rw [hν, hueq]; ring
      obtain ⟨gc0, gcp⟩ := gap μ hD cap hcap0
      rw [hT]
      refine ⟨⟨mul_nonneg huE0.le gc0, ?_⟩, ⟨hsell.1, ?_⟩⟩
      · rw [show (0 < P.uE * ((∫ x, min cap x ∂μ) - cap * (1 - cdf μ cap))) ↔
            0 < (∫ x, min cap x ∂μ) - cap * (1 - cdf μ cap) from
          ⟨fun h => pos_of_mul_pos_right h huE0.le, fun h => mul_pos huE0 h⟩,
          gcp, pos_iff μ hD cap hcap0, hFcap, div_pos_iff_of_pos_right huE0]
        constructor <;> intro h <;> linarith
      · rw [hsell.2, hFq4]
        constructor
        · intro _; linarith
        · intro _; exact div_pos hpos (by linarith)
    · have hν : κ.nu = (P.co + P.cu) / (P.co + P.u) * P.u := (t7.2 hA).1.1 hC
      obtain ⟨hceq, -, hFq4⟩ := (hB4 hA cap q).1 hFB
      subst hceq
      have hν0 : 0 < κ.nu := lt_of_lt_of_le hu hνu
      have hueq : P.u = κ.nu * (1 - cdf μ cap) := by
        have hne : P.co + P.cu ≠ 0 := by linarith
        rw [hFq4, hν]; field_simp; ring
      have hT : (κ.nu - P.uE) * (∫ x, min cap x ∂μ) + P.uE * (∫ x, min cap x ∂μ) - P.u * cap =
          κ.nu * ((∫ x, min cap x ∂μ) - cap * (1 - cdf μ cap)) := by
        rw [hueq]; ring
      unfold CaseA at hA
      have hiff : 0 < cdf μ cap ↔ P.u < P.cu := by
        rw [hFq4, div_pos_iff_of_pos_right (by linarith)]
        constructor <;> intro h <;> linarith
      rw [hT]
      refine ⟨⟨mul_nonneg hν0.le gq0, ?_⟩, ⟨hsell.1, ?_⟩⟩
      · rw [show (0 < κ.nu * ((∫ x, min cap x ∂μ) - cap * (1 - cdf μ cap))) ↔
            0 < (∫ x, min cap x ∂μ) - cap * (1 - cdf μ cap) from
          ⟨fun h => pos_of_mul_pos_right h hν0.le, fun h => mul_pos hν0 h⟩,
          gqp, pos_iff μ hD cap hq, hiff]
        constructor
        · intro h
          rcases huE.lt_or_eq with h' | h'
          · exact h'
          · exfalso; rw [h'] at hA h; push Not at hA; nlinarith
        · intro h; linarith
      · rw [hsell.2, hiff]
