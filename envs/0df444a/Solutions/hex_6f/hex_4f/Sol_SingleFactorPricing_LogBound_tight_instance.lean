-- Prove2me | solution 1 for SingleFactorPricing.LogBound.tight_instance
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T09:51:30.878421+00:00
-- url     : https://prove2.me/submissions/95d48352-bbd7-4e68-a53b-8a258d4f9afe

import Mathlib
import Definitions.hex_f5.hex_2d.Def_SingleFactorPricing_LogBound_aggregateProfit
import Definitions.hex_54.hex_8a.Def_SingleFactorPricing_LogBound_personalizedProfit
import Definitions.hex_f1.hex_c4.Def_SingleFactorPricing_LogBound_filteredDemand
import Definitions.hex_37.hex_3f.Def_SingleFactorPricing_LogBound_factorDemand
import Definitions.hex_c6.hex_49.Def_SingleFactorPricing_LogBound_LogBoundInstance
import Definitions.hex_8c.hex_83.Def_SingleFactorPricing_LogBound_tailLaw
import Definitions.hex_e1.hex_db.Def_SingleFactorPricing_LogBound_tightDemand
import Definitions.hex_7a.hex_33.Def_SingleFactorPricing_LogBound_tightPrice

open MeasureTheory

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
theorem solution (ρ : ℝ) (hρ : 1 < ρ) :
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
