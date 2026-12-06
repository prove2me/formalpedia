-- Prove2me | solution 1 for ShippingContracts.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T20:12:47.058483+00:00
-- url     : https://prove2.me/submissions/a4afe5cc-e3bd-49cd-ac7c-3a38f21bd908

import Mathlib
import Definitions.hex_2a.hex_6d.Def_ShippingContracts_Model

open MeasureTheory ProbabilityTheory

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
theorem solution (P : Params) (hSh : P.Shipping)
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
