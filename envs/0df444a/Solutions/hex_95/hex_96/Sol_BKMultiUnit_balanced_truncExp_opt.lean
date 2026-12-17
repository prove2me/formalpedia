-- Prove2me | solution 1 for BKMultiUnit.balanced_truncExp_opt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:01:52.601753+00:00
-- url     : https://prove2.me/submissions/d4865037-1ce6-4296-975b-3e24073b38eb

import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_03.hex_d3.Def_BKMultiUnit_revOPT
import Theorems.hex_70.hex_a5.Thm_BKMultiUnit_balanced_reserve_revenue

open MeasureTheory Set BKMultiUnit
open scoped ENNReal

private lemma dens_mass (a x y : ℝ) (ha : 0 ≤ a) (h : x ≤ y) :
    (∫⁻ v in Ico x y, ENNReal.ofReal (a * Real.exp (-a*v))) =
    ENNReal.ofReal (Real.exp (-a*x) - Real.exp (-a*y)) := by
  have hc : Continuous (fun v : ℝ => a * Real.exp (-a*v)) := by fun_prop
  have hi := (hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (α := ℝ) (a := x) (b := y))).mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun v => mul_nonneg ha (Real.exp_pos _).le),
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
  congr 1
  have hd (v : ℝ) : HasDerivAt (fun z : ℝ => -Real.exp (-a*z)) (a * Real.exp (-a*v)) v := by
    convert! (((hasDerivAt_id v).const_mul (-a)).exp.neg) using 1 <;> simp [mul_comm]
  simpa [sub_eq_add_neg,add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc.intervalIntegrable x y)

private lemma exp_end {r : ℝ} (hr : 1 ≤ r) :
    Real.exp (-(Real.log r / r) * r) = 1/r := by
  have h : 0 < r := by linarith
  rw [neg_mul,div_mul_cancel₀ _ h.ne',Real.exp_neg,Real.exp_log h,one_div]

private lemma prob {r : ℝ} (hr : 1 ≤ r) : IsProbabilityMeasure (truncExp r) := by
  have hp : 0 < r := by linarith
  have ha : 0 ≤ Real.log r / r := div_nonneg (Real.log_nonneg hr) hp.le
  constructor
  simp only [truncExp,Measure.add_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [dens_mass _ _ _ ha hp.le,exp_end hr]
  simp only [mul_zero,Real.exp_zero]
  rw [← ENNReal.ofReal_add (by have := one_div_le_one_div_of_le zero_lt_one hr; linarith) (by positivity)]
  simp

private lemma tail {r : ℝ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 ≤ p) :
    truncExp r (Ici p) = if p ≤ r then ENNReal.ofReal (Real.exp (-(Real.log r / r)*p)) else 0 := by
  have hrp : 0 < r := by linarith
  have ha : 0 ≤ Real.log r / r := div_nonneg (Real.log_nonneg hr) hrp.le
  simp only [truncExp,Measure.add_apply,withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ici,smul_eq_mul]
  have hs : Ici p ∩ Ico 0 r = Ico p r := by ext x; simp; grind
  rw [hs]
  split_ifs with h
  · simp only [indicator_of_mem (show r ∈ Ici p from h),Pi.one_apply,mul_one]
    rw [dens_mass _ _ _ ha h]
    have hh : Real.exp (-(Real.log r / r)*r) ≤ Real.exp (-(Real.log r / r)*p) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha))
    rw [exp_end hr] at hh ⊢
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hh) (by positivity)]
    simp
  · simp [Ico_eq_empty_of_le (le_of_not_ge h),indicator_of_notMem (show r ∉ Ici p from h)]

private lemma price {r : ℝ} (hr : r ∈ Icc 1 (Real.exp 1)) (p : ℝ) (hp : 0 ≤ p) :
    p * (1 - cdfLeft (truncExp r) p) ≤ 1 := by
  let μ := truncExp r
  let _ : IsProbabilityMeasure μ := prob hr.1
  have he : 1 - cdfLeft μ p = (μ (Ici p)).toReal := by
    rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
    rfl
  change p*(1-cdfLeft μ p) ≤ 1
  rw [he]
  change p * (truncExp r (Ici p)).toReal ≤ 1
  rw [tail hr.1 hp]
  split_ifs with h
  · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have hrp : 0 < r := by linarith [hr.1]
    have hl : Real.log r ≤ 1 := (Real.log_le_iff_le_exp hrp).mpr hr.2
    have hs := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)
    have hz : p/r ≤ Real.exp ((Real.log r / r)*(p-r)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      field_simp
      nlinarith
    have Hz := mul_le_mul_of_nonneg_right hz (Real.exp_pos (-(Real.log r / r)*p)).le
    rw [← Real.exp_add,show Real.log r/r*(p-r)+ -(Real.log r/r)*p = -(Real.log r/r)*r by ring,exp_end hr.1] at Hz
    field_simp at Hz
    convert Hz using 2; ring_nf
  · simp

theorem solution (n : ℕ) (r : ℝ) (hr : r ∈ Icc 1 (Real.exp 1)) :
    revOPT n n (truncExp r) = (n : ℝ≥0∞) := by
  let μ := truncExp r
  let _ : IsProbabilityMeasure μ := prob hr.1
  have hrp : 0 < r := by linarith [hr.1]
  have he (p : ℝ) : 1 - cdfLeft μ p = (μ (Ici p)).toReal := by
    rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
    rfl
  have htail : μ (Ici r) = ENNReal.ofReal (1/r) := by rw [show μ = _ from rfl,tail hr.1 hrp.le,if_pos le_rfl,exp_end hr.1]
  have hr1 : r * (1 - cdfLeft μ r) = 1 := by rw [he,htail,ENNReal.toReal_ofReal (by positivity)]; field_simp
  have hrm : IsMonopolyReserve μ r := ⟨hrp.le, fun p hp => (price hr p hp).trans_eq hr1.symm⟩
  have value (p : ℝ) (hp : IsMonopolyReserve μ p) : revOPTWith n n μ p = n := by
    have hpr : p*(1-cdfLeft μ p) = 1 := le_antisymm (price hr p hp.1) (hr1.ge.trans (hp.2 r hrp.le))
    rw [balanced_reserve_revenue]
    rw [he] at hpr
    have hp1 := congrArg ENNReal.ofReal hpr
    rw [ENNReal.ofReal_mul hp.1,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_one] at hp1
    simp [hp1]
  apply le_antisymm
  · exact iSup_le fun p => iSup_le fun hp => (value p hp).le
  · exact (value r hrm).ge.trans (le_iSup₂_of_le r hrm le_rfl)
