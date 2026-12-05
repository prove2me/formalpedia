-- Prove2me | solution 1 for SingleFactorPricing.LogBound.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T11:21:25.922139+00:00
-- url     : https://prove2.me/submissions/270cccef-982b-451e-b93b-5d657db4e910

import Mathlib
import Definitions.hex_54.hex_8a.Def_SingleFactorPricing_LogBound_personalizedProfit
import Definitions.hex_c6.hex_49.Def_SingleFactorPricing_LogBound_LogBoundInstance
import Definitions.hex_70.hex_c9.Def_KallMayerSLP_ICC_discreteLaw
import Definitions.hex_f5.hex_2d.Def_SingleFactorPricing_LogBound_aggregateProfit
import Definitions.hex_f1.hex_c4.Def_SingleFactorPricing_LogBound_filteredDemand
import Definitions.hex_37.hex_3f.Def_SingleFactorPricing_LogBound_factorDemand
import Definitions.hex_de.hex_0e.Def_SingleFactorPricing_LogBound_priceRatios
import Definitions.hex_89.hex_47.Def_SingleFactorPricing_LogBound_filterIndicator
import Definitions.hex_8c.hex_83.Def_SingleFactorPricing_LogBound_tailLaw
import Definitions.hex_e1.hex_db.Def_SingleFactorPricing_LogBound_tightDemand
import Definitions.hex_7a.hex_33.Def_SingleFactorPricing_LogBound_tightPrice

open MeasureTheory

namespace SingleFactorPricing.LogBound.PEI

lemma ind_eq {N T : Type*} (f : N → ℝ) (pbar : T → N → ℝ) (t : T) (i : N) (q : ℝ) :
    filterIndicator f pbar t i q = (Set.Iic (pbar t i / f i)).indicator 1 q := by
  simp [filterIndicator, Set.indicator, Set.mem_Iic]

lemma integrableOn_ind (r : ℝ) :
    IntegrableOn ((Set.Iic r).indicator (1 : ℝ → ℝ)) (Set.Ioi 0) := by
  refine (integrable_indicator_iff measurableSet_Iic).2 ?_
  refine integrableOn_const ?_
  rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
  simp

lemma integral_ind {r : ℝ} (hr : 0 < r) :
    ∫ q in Set.Ioi (0 : ℝ), (Set.Iic r).indicator (1 : ℝ → ℝ) q = r := by
  rw [integral_indicator_one measurableSet_Iic, Measure.real,
    Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

lemma typeProfit_eq_integral' {N T : Type*} [Fintype N] (d : T → (N → ℝ) → N → ℝ) (f : N → ℝ)
    (pbar : T → N → ℝ) (t : T) (hf : ∀ i, 0 < f i) (hp : ∀ i, 0 < pbar t i) :
    IntegrableOn (typeFilteredDemand d f pbar t) (Set.Ioi 0) ∧
      typeProfit d t (pbar t) = ∫ q in Set.Ioi (0 : ℝ), typeFilteredDemand d f pbar t q := by
  have hfun : typeFilteredDemand d f pbar t = fun q => ∑ i, f i * d t (pbar t) i *
      (Set.Iic (pbar t i / f i)).indicator (1 : ℝ → ℝ) q := by
    funext q; simp only [typeFilteredDemand, ind_eq]
  have hi : ∀ i, IntegrableOn (fun q => f i * d t (pbar t) i *
      (Set.Iic (pbar t i / f i)).indicator (1 : ℝ → ℝ) q) (Set.Ioi 0) :=
    fun i => (integrableOn_ind _).const_mul _
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact integrable_finsetSum _ fun i _ => hi i
  · rw [hfun, integral_finsetSum _ fun i _ => hi i]
    unfold typeProfit
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_ind (div_pos (hp i) (hf i))]
    field_simp [(hf i).ne']

lemma personalizedProfit_eq_integral' {N T : Type*} [Fintype N] [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (d : T → (N → ℝ) → N → ℝ) (f : N → ℝ)
    (pbar : T → N → ℝ) (hf : ∀ i, 0 < f i) (hp : ∀ t i, 0 < pbar t i)
    (hmeas : ∀ i, Measurable fun t => pbar t i)
    (hint : ∀ i, Integrable (fun t => d t (pbar t) i) μ)
    (hbdd : BddAbove (priceRatios f pbar)) :
    IntegrableOn (filteredDemand μ d f pbar) (Set.Ioi 0) ∧
      personalizedProfit μ d pbar = ∫ q in Set.Ioi (0 : ℝ), filteredDemand μ d f pbar q := by
  obtain ⟨B, hB⟩ := hbdd
  have hrB : ∀ t i, pbar t i / f i ≤ B := fun t i => hB ⟨(t, i), rfl⟩
  set ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hF : Integrable (fun p : T × ℝ => typeFilteredDemand d f pbar p.1 p.2) (μ.prod ν) := by
    unfold typeFilteredDemand
    refine integrable_finsetSum _ fun i _ => ?_
    have hg : Integrable (fun p : T × ℝ => |f i * d p.1 (pbar p.1) i| *
        (Set.Iic B).indicator (1 : ℝ → ℝ) p.2) (μ.prod ν) :=
      ((hint i).const_mul (f i)).abs.mul_prod (integrableOn_ind B)
    refine hg.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine (((hint i).aestronglyMeasurable.const_mul (f i)).comp_fst).mul ?_
      refine Measurable.aestronglyMeasurable ?_
      exact Measurable.ite (measurableSet_le measurable_snd
        (((hmeas i).comp measurable_fst).div_const _)) measurable_const measurable_const
    · simp only [filterIndicator]
      split_ifs with h
      · have : p.2 ∈ Set.Iic B := le_trans h (hrB _ _)
        simp [this]
      · simp only [mul_zero, norm_zero]
        exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  refine ⟨hF.integral_prod_right, ?_⟩
  unfold personalizedProfit filteredDemand
  calc ∫ t, typeProfit d t (pbar t) ∂μ
      = ∫ t, ∫ q, typeFilteredDemand d f pbar t q ∂ν ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun t =>
          (typeProfit_eq_integral' d f pbar t hf (hp t)).2)
    _ = ∫ q, ∫ t, typeFilteredDemand d f pbar t q ∂μ ∂ν := integral_integral_swap hF

end SingleFactorPricing.LogBound.PEI

open SingleFactorPricing.LogBound SingleFactorPricing.LogBound.PEI in
theorem SingleFactorPricing.LogBound.PEI.split' {N T : Type*} [Fintype N] [Nonempty N] [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (d : T → (N → ℝ) → N → ℝ) (f : N → ℝ)
    (pbar : T → N → ℝ) (qmin qmax : ℝ) (hf : ∀ i, 0 < f i) (hp : ∀ t i, 0 < pbar t i)
    (hmeas : ∀ i, Measurable fun t => pbar t i)
    (hint : ∀ i, Integrable (fun t => d t (pbar t) i) μ)
    (hqmin : 0 < qmin) (hglb : IsGLB (priceRatios f pbar) qmin)
    (hlub : IsLUB (priceRatios f pbar) qmax) :
    (∀ t i q, q ∈ Set.Icc 0 qmin → filterIndicator f pbar t i q = 1) ∧
      (∀ t i q, qmax < q → filterIndicator f pbar t i q = 0) ∧
      personalizedProfit μ d pbar =
        qmin * filteredDemand μ d f pbar qmin + ∫ q in qmin..qmax, filteredDemand μ d f pbar q := by
  have hlo : ∀ t i, qmin ≤ pbar t i / f i := fun t i => hglb.1 ⟨(t, i), rfl⟩
  have hhi : ∀ t i, pbar t i / f i ≤ qmax := fun t i => hlub.1 ⟨(t, i), rfl⟩
  have h1 : ∀ t i q, q ∈ Set.Icc 0 qmin → filterIndicator f pbar t i q = 1 := fun t i q hq => by
    simp [filterIndicator, le_trans hq.2 (hlo t i)]
  have h2 : ∀ t i q, qmax < q → filterIndicator f pbar t i q = 0 := fun t i q hq => by
    simp [filterIndicator, not_le.2 (lt_of_le_of_lt (hhi t i) hq)]
  refine ⟨h1, h2, ?_⟩
  have hne : (priceRatios f pbar).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hglb
    have := hglb.2 (show qmin + 1 ∈ lowerBounds (∅ : Set ℝ) by simp)
    linarith
  have hle : qmin ≤ qmax := by
    obtain ⟨x, hx⟩ := hne
    exact le_trans (hglb.1 hx) (hlub.1 hx)
  obtain ⟨hI, hR⟩ := personalizedProfit_eq_integral' μ d f pbar hf hp hmeas hint ⟨qmax, hlub.1⟩
  have hzero : ∀ q, qmax < q → filteredDemand μ d f pbar q = 0 := fun q hq => by
    simp [filteredDemand, typeFilteredDemand, h2 _ _ q hq]
  have hconst : ∀ q ∈ Set.Icc 0 qmin,
      filteredDemand μ d f pbar q = filteredDemand μ d f pbar qmin := fun q hq => by
    simp only [filteredDemand, typeFilteredDemand, h1 _ _ q hq,
      h1 _ _ qmin ⟨hqmin.le, le_rfl⟩]
  have hII : IntervalIntegrable (filteredDemand μ d f pbar) volume 0 qmax :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hqmin.le.trans hle)).2
      (hI.mono_set Set.Ioc_subset_Ioi_self)
  have hq0 : 0 ≤ qmax := hqmin.le.trans hle
  have hA : IntervalIntegrable (filteredDemand μ d f pbar) volume 0 qmin := by
    refine hII.mono_set ?_
    rw [Set.uIcc_of_le hqmin.le, Set.uIcc_of_le hq0]
    exact Set.Icc_subset_Icc_right hle
  have hB : IntervalIntegrable (filteredDemand μ d f pbar) volume qmin qmax := by
    refine hII.mono_set ?_
    rw [Set.uIcc_of_le hle, Set.uIcc_of_le hq0]
    exact Set.Icc_subset_Icc_left hqmin.le
  rw [hR, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ioc (0 : ℝ) qmax ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self)
      (fun q hq => hzero q (not_le.1 fun h => hq.2 ⟨hq.1, h⟩)),
    ← intervalIntegral.integral_of_le (hqmin.le.trans hle),
    ← intervalIntegral.integral_add_adjacent_intervals hA hB]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => filteredDemand μ d f pbar qmin)
    (fun q hq => by rw [Set.uIcc_of_le hqmin.le] at hq; exact hconst q hq)]
  simp

namespace SingleFactorPricing.LogBound.TI

variable {ρ : ℝ}

lemma integral_tail (hρ : 1 < ρ) (F : ℝ → ℝ) (hF : Measurable F) (C : ℝ)
    (hC : ∀ x ∈ Set.Icc 1 ρ, |F x| ≤ C) :
    ∫ v, F v ∂tailLaw ρ = (∫ x in Set.Ioo 1 ρ, (x ^ 2)⁻¹ * F x) + F ρ / ρ := by
  have hw : Measurable (fun v : ℝ => Real.toNNReal (v ^ 2)⁻¹) := by fun_prop
  unfold tailLaw
  rw [integral_subtype_comap measurableSet_Icc F, Measure.restrict_add]
  have h1 : ((volume.restrict (Set.Ioo 1 ρ)).withDensity
      (fun v => ENNReal.ofReal (v ^ 2)⁻¹)).restrict (Set.Icc 1 ρ) =
      (volume.restrict (Set.Ioo 1 ρ)).withDensity
        (fun v => ((Real.toNNReal (v ^ 2)⁻¹ : NNReal) : ENNReal)) := by
    rw [restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_right.2 Set.Ioo_subset_Icc_self]
    rfl
  have h2 : (ENNReal.ofReal (1 / ρ) • Measure.dirac ρ).restrict (Set.Icc 1 ρ) =
      ENNReal.ofReal (1 / ρ) • Measure.dirac ρ := by
    rw [Measure.restrict_smul, restrict_dirac, if_pos ⟨hρ.le, le_rfl⟩]
  rw [h1, h2]
  have hiF : IntegrableOn (fun x => (Real.toNNReal (x ^ 2)⁻¹ : ℝ) • F x) (Set.Ioo 1 ρ) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      ((hw.coe_nnreal_real.smul hF).aestronglyMeasurable) C ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    have hx1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith [hx.1]
    have hle : (x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
    have h0 : 0 ≤ (x ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, Real.coe_toNNReal _ h0, abs_of_nonneg h0]
    have := hC x (Set.Ioo_subset_Icc_self hx)
    nlinarith [abs_nonneg (F x)]
  have hid : Integrable F (Measure.dirac ρ) :=
    Integrable.of_bound hF.aestronglyMeasurable (|F ρ|)
      (by rw [ae_dirac_iff (measurableSet_le (hF.norm) measurable_const)]; simp)
  rw [integral_add_measure ((integrable_withDensity_iff_integrable_smul hw).2 hiF)
    (hid.smul_measure ENNReal.ofReal_ne_top), integral_withDensity_eq_integral_smul hw,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo (fun x _ => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.2 (sq_nonneg x))]
  · rw [smul_eq_mul]; ring

lemma integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, (x ^ 2)⁻¹ = 1 / a - 1 / b := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hpos : ∀ x ∈ Set.uIcc a b, 0 < x := fun x hx => by
    rw [Set.uIcc_of_le hab] at hx; linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -x⁻¹)]
  · ring
  · intro x hx
    have h2 : HasDerivAt (fun y : ℝ => -y⁻¹) (-(-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv (hpos x hx).ne').neg
    simpa using h2
  · refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.inv₀ (continuousOn_pow 2) (fun x hx => (pow_pos (hpos x hx) 2).ne')

lemma meas_ind (p : ℝ) : Measurable (fun x : ℝ => if p ≤ x then (1 : ℝ) else 0) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma isProb (hρ : 1 < ρ) : IsProbabilityMeasure (tailLaw ρ) := by
  have h := integral_tail hρ (fun _ => (1 : ℝ)) measurable_const 1 (fun _ _ => by simp)
  simp only [mul_one] at h
  rw [integral_inv_sq one_pos hρ.le, integral_const, smul_eq_mul, mul_one] at h
  refine ⟨?_⟩
  have h' : (tailLaw ρ).real Set.univ = 1 := by rw [h]; ring
  rw [Measure.real, ENNReal.toReal_eq_one_iff] at h'
  exact h'

lemma ind_le (hρ : 1 < ρ) {p : ℝ} (hp : p ≤ 1) :
    ∫ v, (if p ≤ (v : ℝ) then (1 : ℝ) else 0) ∂tailLaw ρ = 1 := by
  haveI := isProb hρ
  have : (fun v : Set.Icc (1 : ℝ) ρ => if p ≤ (v : ℝ) then (1 : ℝ) else 0) = fun _ => 1 := by
    funext v; rw [if_pos (hp.trans v.2.1)]
  rw [this, integral_const]; simp

lemma ind_gt {p : ℝ} (hp : ρ < p) :
    ∫ v, (if p ≤ (v : ℝ) then (1 : ℝ) else 0) ∂tailLaw ρ = 0 := by
  have : (fun v : Set.Icc (1 : ℝ) ρ => if p ≤ (v : ℝ) then (1 : ℝ) else 0) = fun _ => 0 := by
    funext v; rw [if_neg (by linarith [v.2.2])]
  rw [this, integral_zero]

lemma ind_mid (hρ : 1 < ρ) {p : ℝ} (hp1 : 1 < p) (hp : p ≤ ρ) :
    ∫ v, (if p ≤ (v : ℝ) then (1 : ℝ) else 0) ∂tailLaw ρ = 1 / p := by
  rw [integral_tail hρ _ (meas_ind p) 1 (fun x _ => by split_ifs <;> simp), if_pos hp]
  have hset : (fun x : ℝ => (x ^ 2)⁻¹ * if p ≤ x then (1 : ℝ) else 0) =
      (Set.Ici p).indicator (fun x => (x ^ 2)⁻¹) := by
    funext x; simp [Set.indicator, Set.mem_Ici]
  rw [hset, setIntegral_indicator measurableSet_Ici]
  have hI : Set.Ioo 1 ρ ∩ Set.Ici p = Set.Ico p ρ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ico]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [hI, integral_Ico_eq_integral_Ioo, integral_inv_sq (by linarith) hp]
  field_simp
  ring

lemma ind_val (hρ : 1 < ρ) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ ρ) :
    ∫ v, (if p ≤ (v : ℝ) then (1 : ℝ) else 0) ∂tailLaw ρ = min 1 (1 / p) := by
  rcases le_or_gt p 1 with h | h
  · rw [ind_le hρ h, min_eq_left]
    rw [le_div_iff₀ hp0]; linarith
  · rw [ind_mid hρ h hp, min_eq_right]
    rw [div_le_one hp0]; exact h.le

lemma integral_val (hρ : 1 < ρ) : ∫ v, (v : ℝ) ∂tailLaw ρ = 1 + Real.log ρ := by
  rw [integral_tail hρ (fun x => x) measurable_id ρ (fun x hx => by
    rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2)]
  have : ∫ x in Set.Ioo 1 ρ, (x ^ 2)⁻¹ * x = ∫ x in Set.Ioo 1 ρ, x⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    have : x ≠ 0 := by linarith [hx.1]
    field_simp
  rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le,
    integral_inv_of_pos one_pos (by linarith), div_one, div_self (by linarith)]
  ring

end SingleFactorPricing.LogBound.TI

namespace SingleFactorPricing.LogBound.TI

lemma demand_int (ρ p : ℝ) :
    ∫ v, tightDemand ρ v (fun _ => p) 0 ∂tailLaw ρ =
      1 / (1 + Real.log ρ) * ∫ v, (if p ≤ (v : ℝ) then (1 : ℝ) else 0) ∂tailLaw ρ := by
  simp only [tightDemand]
  exact integral_const_mul _ _

lemma agg_eq (ρ q : ℝ) :
    aggregateProfit (tailLaw ρ) (tightDemand ρ) (q • fun _ => 1) =
      q * (1 / (1 + Real.log ρ)) * ∫ v, (if q ≤ (v : ℝ) then (1 : ℝ) else 0) ∂tailLaw ρ := by
  simp only [aggregateProfit, typeProfit, tightDemand, Fin.sum_univ_one, Pi.smul_apply,
    smul_eq_mul, mul_one]
  rw [← integral_const_mul]
  congr 1; funext v; ring

end SingleFactorPricing.LogBound.TI

open SingleFactorPricing.LogBound SingleFactorPricing.LogBound.TI in
theorem SingleFactorPricing.LogBound.TI.tight' (ρ : ℝ) (hρ : 1 < ρ) :
    IsProbabilityMeasure (tailLaw ρ) ∧
      (∫ v, tightDemand ρ v (fun _ => 0) 0 ∂tailLaw ρ = 1 / (1 + Real.log ρ)) ∧
      (∀ p ∈ Set.Ioc (0 : ℝ) ρ, ∫ v, tightDemand ρ v (fun _ => p) 0 ∂tailLaw ρ =
        1 / (1 + Real.log ρ) * min 1 (1 / p)) ∧
      LogBoundInstance (tailLaw ρ) (tightDemand ρ) (fun _ => 1) (tightPrice ρ) 1 ρ
        (1 / (1 + Real.log ρ)) ∧
      (∀ q : ℝ, 0 ≤ q → filteredDemand (tailLaw ρ) (tightDemand ρ) (fun _ => 1) (tightPrice ρ) q =
        factorDemand (tailLaw ρ) (tightDemand ρ) (fun _ => 1) q) ∧
      personalizedProfit (tailLaw ρ) (tightDemand ρ) (tightPrice ρ) = 1 ∧
      ∀ q ∈ Set.Icc (1 : ℝ) ρ, aggregateProfit (tailLaw ρ) (tightDemand ρ) (q • fun _ => 1) =
        1 / (1 + Real.log ρ) := by
  haveI := isProb hρ
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  have hβ : 0 < 1 + Real.log ρ := by linarith
  have hk : 0 ≤ 1 / (1 + Real.log ρ) := by positivity
  have hfd : ∀ q : ℝ, filteredDemand (tailLaw ρ) (tightDemand ρ) (fun _ => 1) (tightPrice ρ) q =
      factorDemand (tailLaw ρ) (tightDemand ρ) (fun _ => 1) q := by
    intro q
    simp [filteredDemand, factorDemand, typeFilteredDemand, filterIndicator, tightDemand,
      tightPrice]
  have hagg : ∀ q : ℝ, 0 < q → aggregateProfit (tailLaw ρ) (tightDemand ρ) (q • fun _ => 1) ≤
      1 / (1 + Real.log ρ) := by
    intro q hq
    rw [agg_eq]
    rcases le_or_gt q 1 with h1 | h1
    · rw [ind_le hρ h1, mul_one]
      nlinarith
    rcases le_or_gt q ρ with h2 | h2
    · rw [ind_mid hρ h1 h2]
      field_simp; rfl
    · rw [ind_gt h2]; simpa using hk
  have hagg1 : aggregateProfit (tailLaw ρ) (tightDemand ρ) ((1 : ℝ) • fun _ => 1) =
      1 / (1 + Real.log ρ) := by
    rw [agg_eq, ind_le hρ le_rfl]; ring
  have hR : priceRatios (fun _ => (1 : ℝ)) (tightPrice ρ) = Set.Icc 1 ρ := by
    ext y
    simp only [priceRatios, tightPrice, div_one, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨v, _, rfl⟩; exact v.2
    · intro hy; exact ⟨⟨y, hy⟩, 0, rfl⟩
  refine ⟨this, ?_, ?_, ?_, fun q _ => hfd q, ?_, ?_⟩
  · rw [demand_int, ind_le hρ zero_le_one, mul_one]
  · rintro p ⟨hp0, hp⟩
    rw [demand_int, ind_val hρ hp0 hp]
  · refine
      { demand_nonneg := ?_
        factor_pos := fun _ => one_pos
        a0 := ?_
        a1 := fun q _ => (hfd q).le
        regular := ?_
        qmin_pos := one_pos
        isGLB_qmin := by rw [hR]; exact isGLB_Icc hρ.le
        isLUB_qmax := by rw [hR]; exact isLUB_Icc hρ.le
        isOptimum := ?_ }
    · intro t p _ i
      simp only [tightDemand]
      exact mul_nonneg hk (by split_ifs <;> norm_num)
    · intro t
      refine ⟨fun _ => by simp only [tightPrice]; linarith [t.2.1], fun p _ => ?_⟩
      simp only [typeProfit, tightDemand, tightPrice, Fin.sum_univ_one, le_refl, if_true,
        mul_one]
      split_ifs with h
      · rw [mul_one]; exact mul_le_mul_of_nonneg_right (by simpa using h) hk
      · simp only [mul_zero]; exact mul_nonneg (by linarith [t.2.1]) hk
    · refine ⟨fun _ => measurable_subtype_coe, fun i => ?_, fun q _ i => ?_⟩
      · simp only [tightDemand, tightPrice, le_refl, if_true, mul_one]
        exact integrable_const _
      · simp only [tightDemand]
        refine Integrable.const_mul (Integrable.of_bound ?_ 1 ?_) _
        · exact ((meas_ind _).comp measurable_subtype_coe).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun v => by split_ifs <;> simp
    · refine IsGreatest.isLUB ⟨⟨1, Set.mem_Ioi.2 one_pos, hagg1⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact hagg q hq
  · simp only [personalizedProfit, typeProfit, tightDemand, tightPrice, Fin.sum_univ_one,
      le_refl, if_true, mul_one]
    rw [integral_mul_const, integral_val hρ]
    field_simp
  · rintro q ⟨hq1, hq⟩
    rw [agg_eq]
    rcases eq_or_lt_of_le hq1 with h | h
    · subst h; rw [ind_le hρ le_rfl]; ring
    · rw [ind_mid hρ h hq]; field_simp

namespace SingleFactorPricing.LogBound.MAIN

lemma partA {N T : Type*} [Fintype N] [Nonempty N] [MeasurableSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ] (d : T → (N → ℝ) → N → ℝ) (f : N → ℝ) (pbar : T → N → ℝ)
    (qmin qmax Rf : ℝ) (h : LogBoundInstance μ d f pbar qmin qmax Rf) :
    personalizedProfit μ d pbar ≤ (1 + Real.log (qmax / qmin)) * Rf := by
  have hp : ∀ t i, 0 < pbar t i := fun t => (h.a0 t).1
  have hpt : ∀ q, 0 < q → q * filteredDemand μ d f pbar q ≤ Rf := by
    intro q hq
    have hagg : aggregateProfit μ d (q • f) = q * factorDemand μ d f q := by
      simp only [aggregateProfit, factorDemand, typeProfit, Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1; funext t; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    calc q * filteredDemand μ d f pbar q ≤ q * factorDemand μ d f q :=
          mul_le_mul_of_nonneg_left (h.a1 q hq.le) hq.le
      _ = aggregateProfit μ d (q • f) := hagg.symm
      _ ≤ Rf := h.isOptimum.1 ⟨q, hq, rfl⟩
  obtain ⟨-, -, hsplit⟩ := PEI.split' μ d f pbar qmin qmax h.factor_pos hp
    h.regular.measurable_price h.regular.integrable_optimal h.qmin_pos h.isGLB_qmin h.isLUB_qmax
  obtain ⟨hI, -⟩ := PEI.personalizedProfit_eq_integral' μ d f pbar h.factor_pos hp
    h.regular.measurable_price h.regular.integrable_optimal ⟨qmax, h.isLUB_qmax.1⟩
  have hqmin := h.qmin_pos
  have hne : (priceRatios f pbar).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    have hg := h.isGLB_qmin
    rw [hc] at hg
    have := hg.2 (show qmin + 1 ∈ lowerBounds (∅ : Set ℝ) by simp)
    linarith
  have hle : qmin ≤ qmax := by
    obtain ⟨x, hx⟩ := hne
    exact le_trans (h.isGLB_qmin.1 hx) (h.isLUB_qmax.1 hx)
  have hGi : IntervalIntegrable (filteredDemand μ d f pbar) volume qmin qmax :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2
      (hI.mono_set fun x hx => lt_trans hqmin hx.1)
  have hgi : IntervalIntegrable (fun x : ℝ => Rf * x⁻¹) volume qmin qmax := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => ?_)
    rw [Set.uIcc_of_le hle] at hx
    exact (lt_of_lt_of_le hqmin hx.1).ne'
  have hint : ∫ q in qmin..qmax, filteredDemand μ d f pbar q ≤ Rf * Real.log (qmax / qmin) := by
    rw [← integral_inv_of_pos hqmin (lt_of_lt_of_le hqmin hle), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle hGi hgi fun q hq => ?_
    have hq0 : 0 < q := lt_of_lt_of_le hqmin hq.1
    rw [← div_eq_mul_inv, le_div_iff₀ hq0, mul_comm]
    exact hpt q hq0
  have h0 := hpt qmin hqmin
  rw [hsplit]
  linarith

lemma integrable_dl {m : ℕ} (θ : Fin m → ℝ) (g : Fin m → ℝ) :
    Integrable g (KallMayerSLP.ICC.discreteLaw θ id) := by
  unfold KallMayerSLP.ICC.discreteLaw
  refine (integrable_finset_sum_measure).2 fun j _ => ?_
  exact Integrable.smul_measure (integrable_dirac enorm_lt_top) ENNReal.ofReal_ne_top

lemma integral_dl {m : ℕ} (θ : Fin m → ℝ) (hθ : ∀ j, 0 ≤ θ j) (g : Fin m → ℝ) :
    ∫ t, g t ∂(KallMayerSLP.ICC.discreteLaw θ id) = ∑ j, θ j * g j := by
  unfold KallMayerSLP.ICC.discreteLaw
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hθ j)]
    simp
  · intro j _
    exact Integrable.smul_measure (integrable_dirac enorm_lt_top) ENNReal.ofReal_ne_top

lemma tele (u : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] (x : ℝ) (n : ℕ)
    (hanti : ∀ j, u (j + 1) ≤ u j) (hP : ∀ j, P j → u j ≤ x) :
    ∑ j ∈ Finset.range (n + 1), (u j - u (j + 1)) * (if P j then 1 else 0) ≤
      min (u 0) x - min (u (n + 1)) x := by
  rw [← Finset.sum_range_sub' (fun j => min (u j) x)]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  · have h1 := hP j hj
    have h2 := hanti j
    rw [min_eq_left h1, min_eq_left (h2.trans h1)]; ring_nf; rfl
  · rw [mul_zero, sub_nonneg]
    exact min_le_min_right x (hanti j)

noncomputable def rr (ρ : ℝ) (n : ℕ) : ℝ := Real.exp (Real.log ρ / n)

noncomputable def uu (ρ : ℝ) (n j : ℕ) : ℝ := if j ≤ n then (rr ρ n ^ j)⁻¹ else 0

noncomputable def th (ρ : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ := uu ρ n j - uu ρ n (j + 1)

noncomputable def dc (ρ : ℝ) (n : ℕ) (j : Fin (n + 1)) (p : Fin 1 → ℝ) (i : Fin 1) : ℝ :=
  if p i ≤ rr ρ n ^ (j : ℕ) then 1 else 0

noncomputable def pc (ρ : ℝ) (n : ℕ) (j : Fin (n + 1)) (_ : Fin 1) : ℝ := rr ρ n ^ (j : ℕ)

end SingleFactorPricing.LogBound.MAIN

namespace SingleFactorPricing.LogBound.MAIN

lemma partC (ρ : ℝ) (n : ℕ) (hρ : 1 < ρ) (hn : 1 ≤ n) :
    (∀ j, 0 < th ρ n j) ∧ ∑ j, th ρ n j = 1 ∧
      LogBoundInstance (KallMayerSLP.ICC.discreteLaw (th ρ n) id) (dc ρ n) (fun _ => 1) (pc ρ n)
        1 ρ 1 ∧
      personalizedProfit (KallMayerSLP.ICC.discreteLaw (th ρ n) id) (dc ρ n) (pc ρ n) =
        1 + n * (1 - (rr ρ n)⁻¹) := by
  set r := rr ρ n with hr_def
  have hL : 0 < Real.log ρ := Real.log_pos hρ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : 1 < r := Real.one_lt_exp_iff.2 (div_pos hL hnpos)
  have hr0 : 0 < r := by linarith
  have hrn : r ^ n = ρ := by
    rw [hr_def, rr, ← Real.exp_nat_mul, mul_div_cancel₀ _ hnpos.ne', Real.exp_log (by linarith)]
  have hu_le : ∀ j, j ≤ n → uu ρ n j = (r ^ j)⁻¹ := fun j hj => by simp [uu, hj, hr_def]
  have hu_gt : ∀ j, n < j → uu ρ n j = 0 := fun j hj => by simp [uu, not_le.2 hj]
  have hanti : ∀ j, uu ρ n (j + 1) ≤ uu ρ n j := by
    intro j
    rcases le_or_gt (j + 1) n with h | h
    · rw [hu_le _ h, hu_le _ (by omega)]
      exact inv_anti₀ (pow_pos hr0 _) (pow_le_pow_right₀ hr1.le (by omega))
    · rw [hu_gt _ h]
      rcases le_or_gt j n with h' | h'
      · rw [hu_le _ h']; positivity
      · rw [hu_gt _ h']
  have hθpos : ∀ j : Fin (n + 1), 0 < th ρ n j := by
    intro j
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.2
    simp only [th]
    rw [hu_le _ hj, sub_pos]
    rcases le_or_gt ((j : ℕ) + 1) n with h | h
    · rw [hu_le _ h]
      exact inv_strictAnti₀ (pow_pos hr0 _) (pow_lt_pow_right₀ hr1 (by omega))
    · rw [hu_gt _ h]; positivity
  have hθ0 : ∀ j, 0 ≤ th ρ n j := fun j => (hθpos j).le
  have hsum_range : ∀ g : ℕ → ℝ, ∑ j : Fin (n + 1), th ρ n j * g j =
      ∑ j ∈ Finset.range (n + 1), (uu ρ n j - uu ρ n (j + 1)) * g j := fun g =>
    Fin.sum_univ_eq_sum_range (fun j => (uu ρ n j - uu ρ n (j + 1)) * g j) (n + 1)
  have hθsum : ∑ j, th ρ n j = 1 := by
    have := hsum_range (fun _ => 1)
    simp only [mul_one] at this
    rw [this, Finset.sum_range_sub', hu_le 0 (Nat.zero_le _), hu_gt _ (by omega)]
    simp
  have hagg : ∀ q : ℝ, aggregateProfit (KallMayerSLP.ICC.discreteLaw (th ρ n) id) (dc ρ n)
      (q • fun _ => 1) = q * ∑ j ∈ Finset.range (n + 1),
        (uu ρ n j - uu ρ n (j + 1)) * (if q ≤ r ^ j then 1 else 0) := by
    intro q
    have htp : ∀ j : Fin (n + 1), typeProfit (dc ρ n) j (q • fun _ => 1) =
        q * if q ≤ r ^ (j : ℕ) then 1 else 0 := fun j => by
      simp only [typeProfit, dc, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, mul_one, hr_def]
    have hs := hsum_range (fun j : ℕ => q * if q ≤ r ^ j then 1 else 0)
    rw [aggregateProfit, integral_dl _ hθ0]
    simp_rw [htp]
    rw [hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hRatios : priceRatios (fun _ => (1 : ℝ)) (pc ρ n) = Set.range fun x : Fin (n + 1) × Fin 1 =>
      r ^ (x.1 : ℕ) := by
    simp [priceRatios, pc, hr_def]
  refine ⟨hθpos, hθsum, ?_, ?_⟩
  · refine
      { demand_nonneg := fun t p _ i => by simp only [dc]; split_ifs <;> norm_num
        factor_pos := fun _ => one_pos
        a0 := fun t => ⟨fun _ => pow_pos hr0 _, fun p hp => ?_⟩
        a1 := fun q _ => le_of_eq ?_
        regular := ⟨fun _ => measurable_of_finite _, fun _ => integrable_dl _ _,
          fun _ _ _ => integrable_dl _ _⟩
        qmin_pos := one_pos
        isGLB_qmin := ?_
        isLUB_qmax := ?_
        isOptimum := ?_ }
    · simp only [typeProfit, dc, pc, Fin.sum_univ_one, le_refl, if_true, mul_one]
      split_ifs with h
      · rw [mul_one]; exact h
      · rw [mul_zero]; exact (pow_pos hr0 _).le
    · simp only [filteredDemand, factorDemand]
      congr 1; funext t
      simp [typeFilteredDemand, filterIndicator, dc, pc]
    · rw [hRatios]
      refine IsLeast.isGLB ⟨⟨(0, 0), by simp⟩, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact one_le_pow₀ hr1.le
    · rw [hRatios]
      refine IsGreatest.isLUB ⟨⟨(Fin.last n, 0), by simp [hrn]⟩, ?_⟩
      rintro _ ⟨x, rfl⟩
      rw [← hrn]
      exact pow_le_pow_right₀ hr1.le (Nat.lt_succ_iff.1 x.1.2)
    · refine IsGreatest.isLUB ⟨⟨1, Set.mem_Ioi.2 one_pos, ?_⟩, ?_⟩
      · simp only
        rw [hagg, one_mul]
        have : ∀ j ∈ Finset.range (n + 1), (uu ρ n j - uu ρ n (j + 1)) *
            (if (1 : ℝ) ≤ r ^ j then 1 else 0) = uu ρ n j - uu ρ n (j + 1) := fun j _ => by
          rw [if_pos (one_le_pow₀ hr1.le), mul_one]
        rw [Finset.sum_congr rfl this, Finset.sum_range_sub', hu_le 0 (Nat.zero_le _),
          hu_gt _ (by omega)]
        simp
      · rintro _ ⟨q, hq, rfl⟩
        have hq0 : 0 < q := hq
        simp only
        rw [hagg]
        have ht := tele (uu ρ n) (fun j => q ≤ r ^ j) q⁻¹ n hanti (fun j hj => by
          rcases le_or_gt j n with h | h
          · rw [hu_le _ h]; exact inv_anti₀ hq0 hj
          · rw [hu_gt _ h]; positivity)
        rw [hu_gt _ (by omega : n < n + 1)] at ht
        have h1 : min (uu ρ n 0) q⁻¹ - min 0 q⁻¹ ≤ q⁻¹ := by
          rw [min_eq_left (inv_nonneg.2 hq0.le)]
          simpa using min_le_right (uu ρ n 0) q⁻¹
        have := mul_le_mul_of_nonneg_left (ht.trans h1) hq0.le
        rwa [mul_inv_cancel₀ hq0.ne'] at this
  · have htp : ∀ j : Fin (n + 1), typeProfit (dc ρ n) j (pc ρ n j) = r ^ (j : ℕ) := fun j => by
      simp [typeProfit, dc, pc, hr_def]
    have hs := hsum_range (fun j : ℕ => r ^ j)
    rw [personalizedProfit, integral_dl _ hθ0]
    simp_rw [htp]
    rw [hs]
    · rw [Finset.sum_range_succ, hu_le n le_rfl, hu_gt _ (by omega : n < n + 1),
        sub_zero, inv_mul_cancel₀ (pow_pos hr0 _).ne']
      have : ∀ j ∈ Finset.range n, (uu ρ n j - uu ρ n (j + 1)) * r ^ j = 1 - r⁻¹ := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        rw [hu_le _ hj'.le, hu_le _ hj', pow_succ]
        field_simp
      rw [Finset.sum_congr rfl this]
      simp
      ring

lemma choose_n (ρ c : ℝ) (hρ : 1 < ρ) (hc : c < 1 + Real.log ρ) :
    ∃ n : ℕ, 1 ≤ n ∧ c < 1 + n * (1 - (rr ρ n)⁻¹) := by
  set L := Real.log ρ
  have hL : 0 < L := Real.log_pos hρ
  set δ := 1 + L - c
  have hδ : 0 < δ := by simp only [δ]; linarith
  refine ⟨⌈L ^ 2 / δ⌉₊ + 1, by omega, ?_⟩
  set n := ⌈L ^ 2 / δ⌉₊ + 1
  have hn : L ^ 2 / δ < n := by
    simp only [n]; push_cast; linarith [Nat.le_ceil (L ^ 2 / δ)]
  have hn' : L ^ 2 < δ * n := by rwa [div_lt_iff₀ hδ, mul_comm] at hn
  have hnpos : (0 : ℝ) < n := by positivity
  set x := L / n
  have hx : 0 < x := div_pos hL hnpos
  have hexp : 1 + x ≤ rr ρ n := by
    have := Real.add_one_le_exp x
    simp only [rr]; linarith
  have hinv : (rr ρ n)⁻¹ ≤ (1 + x)⁻¹ := inv_anti₀ (by linarith) hexp
  have hkey : n * x / (1 + x) = n * L / (n + L) := by
    simp only [x]; field_simp
  have h1 : n * L / (n + L) ≤ n * (1 - (rr ρ n)⁻¹) := by
    rw [← hkey]
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    calc n * x / (1 + x) = n * (1 - (1 + x)⁻¹) := by rw [this]; ring
      _ ≤ n * (1 - (rr ρ n)⁻¹) := by gcongr
  have h2 : c - 1 < n * L / (n + L) := by
    rw [lt_div_iff₀ (by positivity)]
    simp only [δ] at hn'
    nlinarith
  linarith

end SingleFactorPricing.LogBound.MAIN

open SingleFactorPricing.LogBound in
theorem solution.{u, v} :
    (∀ (N : Type u) [Fintype N] [Nonempty N] (T : Type v) [MeasurableSpace T] (μ : Measure T)
        [IsProbabilityMeasure μ] (d : T → (N → ℝ) → N → ℝ) (f : N → ℝ) (pbar : T → N → ℝ)
        (qmin qmax Rf : ℝ),
        LogBoundInstance μ d f pbar qmin qmax Rf →
          personalizedProfit μ d pbar ≤ (1 + Real.log (qmax / qmin)) * Rf) ∧
      (∀ ρ : ℝ, 1 < ρ →
        ∃ (T : Type) (_ : MeasurableSpace T) (μ : Measure T) (d : T → (Fin 1 → ℝ) → Fin 1 → ℝ)
          (pbar : T → Fin 1 → ℝ) (Rf : ℝ),
          IsProbabilityMeasure μ ∧ LogBoundInstance μ d (fun _ => 1) pbar 1 ρ Rf ∧ 0 < Rf ∧
            personalizedProfit μ d pbar = (1 + Real.log ρ) * Rf) ∧
      (∀ ρ c : ℝ, 1 < ρ → c < 1 + Real.log ρ →
        ∃ (m : ℕ) (θ : Fin m → ℝ) (d : Fin m → (Fin 1 → ℝ) → Fin 1 → ℝ)
          (pbar : Fin m → Fin 1 → ℝ) (Rf : ℝ),
          (∀ j, 0 < θ j) ∧ ∑ j, θ j = 1 ∧
            LogBoundInstance (KallMayerSLP.ICC.discreteLaw θ id) d (fun _ => 1) pbar 1 ρ Rf ∧ 0 < Rf ∧
            c * Rf < personalizedProfit (KallMayerSLP.ICC.discreteLaw θ id) d pbar) := by
  refine ⟨fun N _ _ T _ μ _ d f pbar qmin qmax Rf h => MAIN.partA μ d f pbar qmin qmax Rf h,
    fun ρ hρ => ?_, fun ρ c hρ hc => ?_⟩
  · obtain ⟨hP, -, -, hI, -, hR, -⟩ := TI.tight' ρ hρ
    have hβ : 0 < 1 + Real.log ρ := by linarith [Real.log_pos hρ]
    refine ⟨_, inferInstance, tailLaw ρ, tightDemand ρ, tightPrice ρ, 1 / (1 + Real.log ρ), hP, hI,
      by positivity, ?_⟩
    rw [hR]; field_simp
  · obtain ⟨n, hn, hcn⟩ := MAIN.choose_n ρ c hρ hc
    obtain ⟨h1, h2, h3, h4⟩ := MAIN.partC ρ n hρ hn
    exact ⟨n + 1, MAIN.th ρ n, MAIN.dc ρ n, MAIN.pc ρ n, 1, h1, h2, h3, one_pos, by rw [h4]; linarith⟩
