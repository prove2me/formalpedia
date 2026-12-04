-- Prove2me | solution 1 for rogozinStableOvershootMarginalIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:43:54.125307+00:00
-- url     : https://prove2.me/submissions/6962d329-f2b0-43d2-a468-1b4ea3406fc5

import Theorems.hex_92.hex_87.Thm_LanglandsTunnell_integrableOn_and_integral_cpow_mul_one_add_cpow_neg_eq_betaIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Ring
import Theorems.hex_f0.hex_29.Thm_Kyprianou_Ch05_positiveDilationSetLIntegralV1
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open scoped Interval
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

private lemma rbBaseBeta (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    IntegrableOn (fun z : ℝ => z ^ (-q) / (1+z)) (Ioi (0:ℝ)) ∧
    (∫ z : ℝ in Ioi 0, z ^ (-q) / (1+z)) = Real.pi / Real.sin (Real.pi*q) := by
  let a : ℂ := (q : ℂ)
  let b : ℂ := ((1-q : ℝ) : ℂ)
  have ha : 0 < a.re := by simpa [a] using hq
  have hb : 0 < b.re := by simpa [b] using sub_pos.mpr hq1
  obtain ⟨hi,hid⟩ :=
    LanglandsTunnell.integrableOn_and_integral_cpow_mul_one_add_cpow_neg_eq_betaIntegral a b ha hb
  let K (z : ℝ) := (z : ℂ) ^ (b-1) * ((1+z : ℝ) : ℂ) ^ (-(a+b))
  have hK (z : ℝ) (hz : 0 < z) : K z = ((z ^ (-q) / (1+z) : ℝ) : ℂ) := by
    have hq' : b - 1 = ((-q : ℝ) : ℂ) := by dsimp [b]; push_cast; ring
    have h1 : -(a+b) = ((-1 : ℝ) : ℂ) := by dsimp [a,b]; push_cast; ring
    dsimp [K]
    rw [hq', h1, ← Complex.ofReal_cpow hz.le,
      ← Complex.ofReal_cpow (by linarith : 0 ≤ 1+z), Real.rpow_neg_one,
      div_eq_mul_inv, Complex.ofReal_mul]
  have hEq : (fun z => Complex.reCLM (K z)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun z : ℝ => z ^ (-q) / (1+z)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    rw [hK z hz]
    rfl
  refine ⟨(Complex.reCLM.integrable_comp hi).congr hEq, ?_⟩
  rw [← integral_congr_ae hEq, Complex.reCLM.integral_comp_comm hi]
  change Complex.reCLM (∫ z : ℝ in Ioi 0, K z) = _
  rw [show (∫ z : ℝ in Ioi 0, K z) = b.betaIntegral a from hid,
      Complex.betaIntegral_eq_Gamma_mul_div b a hb ha]
  have hba : b+a = 1 := by dsimp [a,b]; push_cast; ring
  rw [hba, Complex.Gamma_one, div_one, mul_comm]
  change ((Complex.Gamma ((q : ℝ) : ℂ)) *
    Complex.Gamma ((1-q : ℝ) : ℂ)).re = _
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, Real.Gamma_mul_Gamma_one_sub]

private noncomputable def rbC (q : ℝ) := Real.sin (Real.pi*q) / Real.pi
private noncomputable def rbG (q d z : ℝ) := z ^ (-q) / (d+z)
private noncomputable def rbK (q d z : ℝ) := rbC q * d ^ q * rbG q d z
private noncomputable def rbD (q p d b z : ℝ) := rbK q d z * (b/(1+z)) ^ p

private lemma rbSinePos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    0 < Real.sin (Real.pi*q) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hq)
    (by simpa using mul_lt_mul_of_pos_left hq1 Real.pi_pos)

private lemma rbCPos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    0 < rbC q :=
  div_pos (rbSinePos hq hq1) Real.pi_pos

private lemma rbGNonneg {q d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
    0 ≤ rbG q d z :=
  div_nonneg (Real.rpow_nonneg hz.le _) (by linarith)

private lemma rbGScale (q : ℝ) {d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
    d * rbG q d (d*z) = d ^ (-q) * rbG q 1 z := by
  dsimp [rbG]
  rw [Real.mul_rpow hd.le hz.le]
  field_simp [hd.ne', show 1+z ≠ 0 by linarith, show d+d*z ≠ 0 by positivity]

private lemma rbGScaleInt (q : ℝ) {d : ℝ} (hd : 0 < d) {S : Set ℝ}
    (hS : MeasurableSet S) (hSp : S ⊆ Ioi 0) :
    (∫⁻ z in (fun u : ℝ => u/d) ⁻¹' S, ENNReal.ofReal (rbG q d z)) =
      ENNReal.ofReal (d ^ (-q)) * ∫⁻ z in S, ENNReal.ofReal (rbG q 1 z) := by
  rw [Kyprianou.Ch05.positiveDilationSetLIntegralV1 d hd
    (fun z => ENNReal.ofReal (rbG q d z))
    (by unfold rbG; fun_prop) S hS]
  rw [← lintegral_const_mul _ (by unfold rbG; fun_prop)]
  rw [← lintegral_const_mul _ (by unfold rbG; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hS] with z hz
  rw [← ENNReal.ofReal_mul hd.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), rbGScale q hd (hSp hz)]

private lemma rbGBeta (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (d : ℝ) (hd : 0 < d) :
    (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (rbG q d z)) =
      ENNReal.ofReal (d ^ (-q) * (Real.pi / Real.sin (Real.pi*q))) := by
  have he : (fun u : ℝ => u/d) ⁻¹' Ioi 0 = Ioi 0 := by
    ext u
    simp [hd]
  obtain ⟨hi,hs⟩ := rbBaseBeta q hq hq1
  have hnn : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ rbG q 1 z := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact rbGNonneg (by norm_num) hz
  have hz := ofReal_integral_eq_lintegral_ofReal hi hnn
  change ENNReal.ofReal (∫ z in Ioi (0:ℝ), rbG q 1 z) =
    (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (rbG q 1 z)) at hz
  rw [← he, rbGScaleInt q hd measurableSet_Ioi (Subset.rfl),
    ← hz, show (∫ z in Ioi (0:ℝ), rbG q 1 z) = _ from hs,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]

private lemma rbGInt (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (d : ℝ) (hd : 0 < d) :
    IntegrableOn (rbG q d) (Ioi 0) ∧
      (∫ z in Ioi (0:ℝ), rbG q d z) = d ^ (-q) * (Real.pi / Real.sin (Real.pi*q)) := by
  have hnn : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ rbG q d z := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact rbGNonneg hd hz
  have hm : Measurable (rbG q d) := by unfold rbG; fun_prop
  have hv := rbGBeta q hq hq1 d hd
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩, ?_⟩
  · rw [hv]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable, hv,
      ENNReal.toReal_ofReal (by positivity [rbSinePos hq hq1])]

private lemma rbKNonneg {q d z : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hd : 0 < d) (hz : 0 < z) : 0 ≤ rbK q d z :=
  mul_nonneg (mul_nonneg (rbCPos hq hq1).le (Real.rpow_nonneg hd.le _))
    (rbGNonneg hd hz)

private lemma rbKScaleInt (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {d : ℝ} (hd : 0 < d) {S : Set ℝ} (hS : MeasurableSet S) (hSp : S ⊆ Ioi 0) :
    (∫⁻ z in (fun u : ℝ => u/d) ⁻¹' S, ENNReal.ofReal (rbK q d z)) =
      ∫⁻ z in S, ENNReal.ofReal (rbK q 1 z) := by
  have hdn : 0 ≤ rbC q * d ^ q := mul_nonneg (rbCPos hq hq1).le (Real.rpow_nonneg hd.le _)
  change (∫⁻ z in (fun u : ℝ => u/d) ⁻¹' S,
      ENNReal.ofReal ((rbC q * d ^ q) * rbG q d z)) =
        ∫⁻ z in S, ENNReal.ofReal ((rbC q * (1:ℝ) ^ q) * rbG q 1 z)
  simp only [Real.one_rpow, mul_one]
  have hL : (fun z : ℝ => ENNReal.ofReal ((rbC q * d ^ q) * rbG q d z)) =
      (fun z : ℝ => ENNReal.ofReal (rbC q * d ^ q) * ENNReal.ofReal (rbG q d z)) :=
    funext (fun _ => ENNReal.ofReal_mul hdn)
  have hR : (fun z : ℝ => ENNReal.ofReal (rbC q * rbG q 1 z)) =
      (fun z : ℝ => ENNReal.ofReal (rbC q) * ENNReal.ofReal (rbG q 1 z)) :=
    funext (fun _ => ENNReal.ofReal_mul (rbCPos hq hq1).le)
  rw [hL, hR, lintegral_const_mul _ (by unfold rbG; fun_prop),
      rbGScaleInt q hd hS hSp, lintegral_const_mul _ (by unfold rbG; fun_prop),
      ← mul_assoc, ← ENNReal.ofReal_mul hdn]
  congr 2
  calc
    (rbC q * d ^ q) * d ^ (-q) = rbC q * (d ^ q * d ^ (-q)) := by ring
    _ = rbC q := by rw [← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma rbKMass (q d : ℝ) (hq : 0 < q) (hq1 : q < 1) (hd : 0 < d) :
    (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (rbK q d z)) = 1 := by
  have he : (fun u : ℝ => u/d) ⁻¹' Ioi 0 = Ioi 0 := by
    ext u
    simp [hd]
  rw [← he, rbKScaleInt q hq hq1 hd measurableSet_Ioi Subset.rfl]
  simp only [rbK, Real.one_rpow, mul_one, ENNReal.ofReal_mul (rbCPos hq hq1).le]
  rw [lintegral_const_mul _ (by unfold rbG; fun_prop),
    rbGBeta q hq hq1 1 (by norm_num), Real.one_rpow, one_mul,
    ← ENNReal.ofReal_mul (rbCPos hq hq1).le, rbC,
    show Real.sin (Real.pi*q) / Real.pi * (Real.pi / Real.sin (Real.pi*q)) = 1 by
      field_simp [(rbSinePos hq hq1).ne', Real.pi_ne_zero],
    ENNReal.ofReal_one]

private lemma rbKFinite (q d : ℝ) (hq : 0 < q) (hq1 : q < 1) (hd : 0 < d) :
    IntegrableOn (rbK q d) (Ioi 0) := by
  have h : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ rbK q d z := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact rbKNonneg hq hq1 hd hz
  have hm : Measurable (rbK q d) := by unfold rbK rbG; fun_prop
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h).2 ?_⟩
  rw [rbKMass q d hq hq1 hd]
  exact ENNReal.one_lt_top

private lemma rbPhi (q d y : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hd : 0 < d) (hy : 0 ≤ y) :
    ENNReal.ofReal (rogozinPhi q (y/d)) =
       ∫⁻ t in Ioc (0:ℝ) y, ENNReal.ofReal (rbK q d t) := by
  have he : (fun u : ℝ => u/d) ⁻¹' Ioc 0 (y/d) = Ioc 0 y := by
    ext u
    simp [hd, div_le_div_iff_of_pos_right hd]
  have hnn : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (y/d)), 0 ≤ rbK q 1 t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact rbKNonneg hq hq1 (by norm_num) ht.1
  have hi := (rbKFinite q 1 hq hq1 (by norm_num)).mono_set
    (show Ioc (0:ℝ) (y/d) ⊆ Ioi 0 from fun _ hx => hx.1)
  rw [← he, rbKScaleInt q hq hq1 hd measurableSet_Ioc (fun _ ht => ht.1),
    ← ofReal_integral_eq_lintegral_ofReal hi hnn]
  unfold rogozinPhi
  rw [if_neg (not_lt.mpr (div_nonneg hy hd.le))]
  simp only [rbK, rbG, Real.one_rpow, mul_one, integral_const_mul, rbC]

private lemma rbPhiNonneg {q u : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    0 ≤ rogozinPhi q u := by
  by_cases hu : u < 0
  · simp [rogozinPhi, hu]
  · rw [rogozinPhi, if_neg hu]
    refine mul_nonneg (rbCPos hq hq1).le (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact rbGNonneg (by norm_num) ht.1

private lemma rbPhiBound {q u : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    rogozinPhi q u ≤ 1 := by
  by_cases hu : u < 0
  · simp [rogozinPhi, hu]
  · apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
    rw [ENNReal.ofReal_one, ← div_one u, rbPhi q 1 u hq hq1 (by norm_num) (not_lt.mp hu),
      ← rbKMass q 1 hq hq1 (by norm_num)]
    exact lintegral_mono_set (fun _ ht => ht.1)

private lemma rbReflect (p a t : ℝ) (hp : 0 < p) (ha : 0 < a) (ht : 0 < t) :
    (∫ v in (0:ℝ)..a, v ^ (p-1) * (a+t-v) ^ (-p-1)) =
      (a/t) ^ p / (p*(a+t)) := by
  let D (v : ℝ) := v ^ (p-1) * (a+t-v) ^ (-p-1)
  let F (v : ℝ) := (v / (a+t-v)) ^ p
  have hD : IntervalIntegrable D volume 0 a := by
    have hP := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := a)
      (r := p-1) (show -1 < p-1 by linarith)
    have hQ : ContinuousOn (fun v : ℝ => (a+t-v) ^ (-p-1)) (Icc 0 a) := by
      intro v hv
      have hV : a+t-v ≠ 0 := ne_of_gt (by linarith [hv.2])
      exact ((Real.continuousAt_rpow_const _ _ (Or.inl hV)).comp
        (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    exact hP.mul_continuousOn (by simpa [uIcc_of_le ha.le] using hQ)
  have hF : ContinuousOn F (Icc 0 a) := by
    intro v hv
    have hV : a+t-v ≠ 0 := ne_of_gt (by linarith [hv.2])
    exact ((Real.continuousAt_rpow_const _ _ (Or.inr hp.le)).comp
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
        hV)).continuousWithinAt
  have hDeriv (v : ℝ) (hv : v ∈ Ioo (0:ℝ) a) :
      HasDerivAt F ((p*(a+t)) * D v) v := by
    have hden : 0 < a+t-v := by linarith [hv.2]
    have hh : HasDerivAt (fun u : ℝ => u / (a+t-u))
        ((1*(a+t-v) - v * (-1))/(a+t-v)^2) v :=
      (hasDerivAt_id v).div ((hasDerivAt_id v).const_sub (a+t)) hden.ne'
    have e := hh.rpow_const (p := p) (Or.inl (div_pos hv.1 hden).ne')
    convert e using 1
    dsimp [D]
    rw [Real.div_rpow hv.1.le hden.le]
    have hPow : (a+t-v) ^ (-p-1) =
        ((a+t-v) ^ (p-1) * (a+t-v)^2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hden, ← Real.rpow_neg hden.le]
      congr 1
      norm_num
      ring
    rw [hPow]
    field_simp [hden.ne', (Real.rpow_pos_of_pos hden (p-1)).ne']
    <;> ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hF hDeriv
    (hD.const_mul (p*(a+t)))
  rw [intervalIntegral.integral_const_mul] at eq
  unfold F at eq
  rw [show a+t-a=t by ring, sub_zero, zero_div, Real.zero_rpow hp.ne', sub_zero] at eq
  apply (eq_div_iff (mul_pos hp (by linarith : 0 < a+t)).ne').2
  simpa only [mul_comm] using eq

private lemma rbUndershootInt (p a t : ℝ) (hp : 0 < p) (ha : 0 < a) (ht : 0 < t) :
    (∫ s in Ioc (0:ℝ) a, (a-s) ^ (p-1) * (s+t) ^ (-p-1)) =
     a ^ p * t ^ (-p) / (p * (a+t)) := by
  rw [← intervalIntegral.integral_of_le ha.le]
  let f (v : ℝ) := v ^ (p-1) * (a+t-v) ^ (-p-1)
  have hE : (fun s : ℝ => (a-s) ^ (p-1) * (s+t) ^ (-p-1)) =
      (fun s : ℝ => f (a-s)) := by
    funext s
    unfold f
    rw [show a+t-(a-s)=s+t by ring]
  rw [hE, intervalIntegral.integral_comp_sub_left f a, sub_self, sub_zero]
  change (∫ v in (0:ℝ)..a, v ^ (p-1) * (a+t-v) ^ (-p-1)) = _
  rw [rbReflect p a t hp ha ht, Real.div_rpow ha.le ht.le, Real.rpow_neg ht.le]
  simp only [div_eq_mul_inv]


theorem solution (p a y : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (hy : 0 ≤ y) :
    (∫⁻ t in Ioc (0:ℝ) y, ∫⁻ s in Ioc (0:ℝ) a, ENNReal.ofReal
      (p * Real.sin (Real.pi*p) / Real.pi * (a-s) ^ (p-1) * (s+t) ^ (-p-1))) =
    ENNReal.ofReal (rogozinPhi p (y/a)) := by
  rw [rbPhi p a y hp hp1 ha hy]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  let m (s : ℝ) := (a-s) ^ (p-1) * (s+t) ^ (-p-1)
  have hs : (∫ s in Ioc (0:ℝ) a, m s) = a ^ p * t ^ (-p) / (p*(a+t)) :=
    rbUndershootInt p a t hp ha ht0
  have hmi : IntegrableOn m (Ioc 0 a) := by
    by_contra! hbad
    rw [integral_undef hbad] at hs
    have hpos : 0 < a ^ p * t ^ (-p) / (p*(a+t)) := by positivity
    linarith
  have hnn : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) a), 0 ≤ rbC p * p * m s := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hsa
    apply mul_nonneg (mul_nonneg (rbCPos hp hp1).le hp.le)
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hsa.2) _)
      (Real.rpow_nonneg (by linarith [hsa.1]) _)
  have hInt := ofReal_integral_eq_lintegral_ofReal
    (hmi.const_mul (rbC p * p)) hnn
  have hE : (fun s : ℝ => ENNReal.ofReal
    (p * Real.sin (Real.pi*p) / Real.pi * (a-s) ^ (p-1) * (s+t) ^ (-p-1))) =
      fun s : ℝ => ENNReal.ofReal (rbC p * p * m s) := by
    funext s
    congr 1
    unfold m rbC
    ring
  rw [hE, ← hInt, integral_const_mul, hs]
  congr 1
  unfold rbK rbG
  field_simp [hp.ne', show a+t ≠ 0 by linarith]
  <;> ring
