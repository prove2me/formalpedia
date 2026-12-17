-- Prove2me | solution 1 for BKMultiUnit.truncExp_model
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:53:23.218385+00:00
-- url     : https://prove2.me/submissions/3035eec1-5ea4-4959-b52b-436026703e6b

import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
open BKMultiUnit MeasureTheory Set SinglePointPricing.Det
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

private lemma tcdf {r : ℝ} (hr : 1 ≤ r) (v : ℝ) :
    1 - cdfLeft (truncExp r) v = ((truncExp r) (Ici v)).toReal := by
  let _ : IsProbabilityMeasure (truncExp r) := prob hr
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
  rfl

private lemma vd {r : ℝ} (hr : 1 ≤ r) : IsValueDist (truncExp r) := by
  refine ⟨prob hr,?_⟩
  have h := tcdf hr 0
  rw [tail hr le_rfl,if_pos (by linarith : (0:ℝ) ≤ r)] at h
  simp only [mul_zero,Real.exp_zero,ENNReal.ofReal_one,ENNReal.toReal_one] at h
  let _ : IsProbabilityMeasure (truncExp r) := prob hr
  exact (ENNReal.toReal_eq_zero_iff _).mp (show cdfLeft (truncExp r) 0 = 0 by linarith) |>.resolve_right (measure_ne_top _ _)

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

private lemma family_mem {s : ℝ} (hs : s ∈ Icc 1 (Real.exp 1)) : truncExp s ∈ lambdaRegClass 0 := by
  have hs0 : 0 < s := by linarith [hs.1]
  let _ := prob hs.1
  have tailS (p : ℝ) (hp : 0 ≤ p) : sf (truncExp s) p = if p ≤ s then Real.exp (-(Real.log s/s)*p) else 0 := by
    simp only [sf,tail hs.1 hp]; split_ifs <;> simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine ⟨vd hs.1,?_,s,?_,hs0.le,?_⟩
  · have he : {v : ℝ | 0 ≤ v ∧ 0 < sf (truncExp s) v} = Icc 0 s := by
      ext x; by_cases hx : 0 ≤ x <;> by_cases hxs : x ≤ s <;> simp [hx,hxs,tailS x,Real.exp_pos]
    simp only [IsAlphaSR,he,sub_zero]
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have hxy := (convex_Icc (0:ℝ) s) hx hy ha hb hab
    simp only [smul_eq_mul] at *
    rw [GammaAInv,if_pos rfl,tailS _ hxy.1,if_pos hxy.2,Real.log_exp,
      GammaAInv,if_pos rfl,tailS _ hx.1,if_pos hx.2,Real.log_exp,
      GammaAInv,if_pos rfl,tailS _ hy.1,if_pos hy.2,Real.log_exp]; linarith only [le_of_eq (by ring : -( -(Real.log s/s)*(a*x+b*y)) = a*(-( -(Real.log s/s)*x))+b*(-( -(Real.log s/s)*y)))]
  · rw [Measure.mem_support_iff_forall]
    intro U hU
    have hm : 0 < truncExp s {s} := by
      simp only [truncExp,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton s),indicator_of_mem (mem_singleton s),Pi.one_apply,smul_eq_mul,mul_one]
      exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hs0)).trans_le (le_add_self)
    exact hm.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  · intro p hp
    have he : s*(1-cdfLeft (truncExp s) s) = 1 := by
      rw [tcdf hs.1,tail hs.1 hs0.le,if_pos le_rfl,exp_end hs.1,ENNReal.toReal_ofReal (by positivity)]
      field_simp
    rw [he]; exact price hs _ hp

theorem solution (r : ℝ) (hr : r ∈ Set.Icc (1:ℝ) (Real.exp 1)) :
    truncExp r ∈ lambdaRegClass 0 ∧ IsMonopolyReserve (truncExp r) r ∧
    ∀ v : ℝ, 0 ≤ v → truncExp r (Set.Ici v) =
      if v ≤ r then ENNReal.ofReal (Real.exp (-(Real.log r/r)*v)) else 0 := by
  have hrp : 0 < r := by linarith [hr.1]
  refine ⟨family_mem hr,⟨hrp.le,?_⟩,fun v hv => tail hr.1 hv⟩
  intro p hp
  have he : r*(1-cdfLeft (truncExp r) r) = 1 := by
    rw [tcdf hr.1,tail hr.1 hrp.le,if_pos le_rfl,exp_end hr.1,ENNReal.toReal_ofReal (by positivity)]
    field_simp
  rw [he]; exact price hr _ hp
