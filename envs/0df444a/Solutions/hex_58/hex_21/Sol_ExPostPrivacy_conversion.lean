-- Prove2me | solution 1 for ExPostPrivacy.conversion
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:29:14.29791+00:00
-- url     : https://prove2.me/submissions/d309b0e9-786f-4b07-bbd6-c7e042f16f73

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting
import Theorems.hex_52.hex_47.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi
import Theorems.hex_7f.hex_cf.Thm_ZCDPtoGDP_Sharp_eq_7
open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp ExPostPrivacy
open scoped ENNReal NNReal

private theorem binary_inequality (p q r ρ a : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : q < r) (ha : 1 < a)
    (hz : renyiDiv a (bern p) (bern q) ≤ ((ρ*a : ℝ) : EReal)) :
    a * Real.log p + (1-a) * Real.log r ≤ (a-1) * (ρ*a) := by
  have h : 0 < a-1 := sub_pos.mpr ha
  rw [(Aux.bern_renyi p q a hp.le hp' hq hq' ha).2] at hz
  have hpow : ENNReal.ofReal r ^ (1-a) ≤ ENNReal.ofReal q ^ (1-a) := by
    rw [show 1-a = -(a-1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hr.le) h.le
  have he : ENNReal.ofReal p ^ a * ENNReal.ofReal r ^ (1-a) ≤
      ENNReal.ofReal p ^ a * ENNReal.ofReal q ^ (1-a) +
        ENNReal.ofReal (1-p) ^ a * ENNReal.ofReal (1-q) ^ (1-a) :=
    (mul_le_mul_right hpow _).trans le_self_add
  have hpos : (0 : EReal) ≤ ((a-1)⁻¹ : ℝ) := EReal.coe_nonneg.mpr (inv_pos.mpr h).le
  have hh := (mul_le_mul_of_nonneg_left (ENNReal.log_le_log he) hpos).trans hz
  rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_rpow,
    ENNReal.log_ofReal_of_pos hp, ENNReal.log_ofReal_of_pos (hq.trans_lt hr),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul,
    EReal.coe_le_coe_iff] at hh
  exact (inv_mul_le_iff₀ h).mp hh

private theorem binary_dp (p q ρ β : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 ≤ ρ) (hb : 0 < β) (hb' : β < 1)
    (hz : ∀ a : ℝ, 1 < a → renyiDiv a (bern p) (bern q) ≤ ((ρ*a : ℝ) : EReal)) :
    p ≤ Real.exp (convert ρ β) * q + β := by
  by_contra! h
  have hβp : β < p := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) h
  have hp0 := hb.trans hβp
  have hq0 : q < p / Real.exp (convert ρ β) := by
    rw [lt_div_iff₀ (Real.exp_pos _), mul_comm]
    linarith
  obtain ⟨r,hqr,hpr⟩ := exists_between hq0
  have hr0 := hq.trans_lt hqr
  have hlog := Real.log_lt_log (mul_pos hr0 (Real.exp_pos _))
    ((lt_div_iff₀ (Real.exp_pos _)).mp hpr)
  rw [Real.log_mul hr0.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  let L := Real.log (1/β)
  have hL : 0 < L := Real.log_pos ((one_lt_div hb).mpr hb')
  let c := Real.log p - Real.log r - ρ
  have hc : 2 * Real.sqrt (ρ*L) < c := by
    unfold convert at hlog
    unfold c L
    linarith
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  let u := 2*L/c
  have hu : 0 < u := by unfold u; positivity
  have huc : u*c = 2*L := div_mul_cancel₀ _ hc0.ne'
  have hsq : 4*ρ*L < c^2 := by
    nlinarith [Real.sq_sqrt (mul_nonneg hr hL.le), Real.sqrt_nonneg (ρ*L)]
  have hsmall : u^2 * ρ < L := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg c)
    calc
      u^2 * ρ * c^2 = L * (4*ρ*L) := by
        calc
          _ = (u*c)^2 * ρ := by ring
          _ = _ := by rw [huc]; ring
      _ < _ := mul_lt_mul_of_pos_left hsq hL
  have hlarge : -L < Real.log p := by
    unfold L
    rw [one_div, Real.log_inv, neg_neg]
    exact Real.log_lt_log hb hβp
  have ha : 1 < 1 + u := by linarith
  have he := binary_inequality p q r ρ (1+u) hp0 hp' hq hq' hqr ha (hz _ ha)
  unfold c at huc
  linarith only [he,huc,hsmall,hlarge]

private theorem event_bound {Y : Type} [MeasurableSpace Y] (U V : Measure Y)
    [IsProbabilityMeasure U] [IsProbabilityMeasure V] (ρ β : ℝ)
    (hr : 0 ≤ ρ) (hb : 0 < β) (hb' : β < 1)
    (hz : PairZ U V ρ) (S : Set Y) (hS : MeasurableSet S) :
    U.real S ≤ Real.exp (convert ρ β) * V.real S + β := by
  let φ := S.indicator (fun _ => (1 : ℝ))
  have ht : IsTest φ := by
    refine ⟨measurable_const.indicator hS,?_⟩
    intro y
    by_cases hy : y ∈ S <;> simp [φ, hy]
  have hi (P : Measure Y) : (∫ y, φ y ∂P) = P.real S := by
    simp [φ, integral_indicator hS]
  apply binary_dp _ _ _ _ measureReal_nonneg measureReal_le_one
    measureReal_nonneg measureReal_le_one hr hb hb'
  intro a ha
  have hd := (eq_7 U V φ ht a ha).1.trans (hz a ha).1
  rwa [hi,hi] at hd


theorem solution {X Y : Type} [MeasurableSpace Y] (adj : X → X → Prop)
    (M : X → Measure Y) (hp : ∀ x, IsProbabilityMeasure (M x))
    (ρ δ β : ℝ) (hr : 0 ≤ ρ) (hd : 0 ≤ δ) (hb : 0 < β) (hb' : β < 1)
    (hz : ∀ x x', adj x x' → Approx (M x) (M x') ρ δ) :
    ContinualCounting.IsApproxDP adj M (convert ρ β) (δ + β) := by

  intro x x' hx S hS
  obtain ⟨U,V,hU,hV,_,hd',hu,hv,hz'⟩ := hz x x' hx
  have he := event_bound U V ρ β hr hb hb' hz' S hS
  have hm := hp
  have hu' := ENNReal.toReal_mono (measure_ne_top _ _) (hu Sᶜ)
  have hv' := ENNReal.toReal_mono (measure_ne_top _ _) (hv S)
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hd'), ← measureReal_def,
    probReal_compl_eq_one_sub hS] at hu' hv'
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (by positivity)]
  change (M x).real S ≤ Real.exp (convert ρ β) * (M x').real S + (δ + β)
  linarith only [hu', mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hd'),
    mul_le_mul_of_nonneg_left hv' (Real.exp_pos (convert ρ β)).le, mul_nonneg hd hb.le]
