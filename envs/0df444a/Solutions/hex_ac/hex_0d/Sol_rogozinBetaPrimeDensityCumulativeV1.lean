-- Prove2me | solution 1 for rogozinBetaPrimeDensityCumulativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:24:03.816642+00:00
-- url     : https://prove2.me/submissions/bc520c7c-ff92-4b97-aa53-22aa87a58ecc

import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Theorems.hex_f0.hex_29.Thm_Kyprianou_Ch05_positiveDilationSetLIntegralV1
import Theorems.hex_92.hex_87.Thm_LanglandsTunnell_integrableOn_and_integral_cpow_mul_one_add_cpow_neg_eq_betaIntegral
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false
theorem solution (p a y : ℝ) (hp : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hy : 0 ≤ y) :
    (∫⁻ t in Ioc (0:ℝ) y,
      ENNReal.ofReal (Real.sin (Real.pi*p)/Real.pi * a^p * t^(-p)/(a+t))) =
      ENNReal.ofReal (rogozinPhi p (y/a)) := by
  have rbBaseBeta (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
      IntegrableOn (fun z : ℝ => z ^ (-q) / (1+z)) (Ioi (0:ℝ)) := by
    let a : ℂ := (q : ℂ)
    let b : ℂ := ((1-q : ℝ) : ℂ)
    have ha : 0 < a.re := by simpa [a] using hq
    have hb : 0 < b.re := by simpa [b] using sub_pos.mpr hq1
    obtain ⟨hi,_⟩ :=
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
    exact (Complex.reCLM.integrable_comp hi).congr hEq

  let rbC (q : ℝ) := Real.sin (Real.pi*q) / Real.pi
  let rbG (q d z : ℝ) := z ^ (-q) / (d+z)
  let rbK (q d z : ℝ) := rbC q * d ^ q * rbG q d z

  have rbSinePos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
      0 < Real.sin (Real.pi*q) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hq)
      (by simpa using mul_lt_mul_of_pos_left hq1 Real.pi_pos)

  have rbCPos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
      0 < rbC q :=
    div_pos (rbSinePos hq hq1) Real.pi_pos

  have rbGNonneg {q d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
      0 ≤ rbG q d z :=
    div_nonneg (Real.rpow_nonneg hz.le _) (by linarith)

  have rbGScale (q : ℝ) {d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
      d * rbG q d (d*z) = d ^ (-q) * rbG q 1 z := by
    dsimp [rbG]
    rw [Real.mul_rpow hd.le hz.le]
    field_simp [hd.ne', show 1+z ≠ 0 by linarith, show d+d*z ≠ 0 by positivity]

  have rbGScaleInt (q : ℝ) {d : ℝ} (hd : 0 < d) {S : Set ℝ}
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

  have rbKNonneg {q d z : ℝ} (hq : 0 < q) (hq1 : q < 1)
      (hd : 0 < d) (hz : 0 < z) : 0 ≤ rbK q d z :=
    mul_nonneg (mul_nonneg (rbCPos hq hq1).le (Real.rpow_nonneg hd.le _))
      (rbGNonneg hd hz)

  have rbKScaleInt (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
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

  have rbPhi (q d y : ℝ) (hq : 0 < q) (hq1 : q < 1)
      (hd : 0 < d) (hy : 0 ≤ y) :
      ENNReal.ofReal (rogozinPhi q (y/d)) =
         ∫⁻ t in Ioc (0:ℝ) y, ENNReal.ofReal (rbK q d t) := by
    have he : (fun u : ℝ => u/d) ⁻¹' Ioc 0 (y/d) = Ioc 0 y := by
      ext u
      simp [hd, div_le_div_iff_of_pos_right hd]
    have hnn : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (y/d)), 0 ≤ rbK q 1 t := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact rbKNonneg hq hq1 (by norm_num) ht.1
    have hi0 : IntegrableOn (rbK q 1) (Ioi 0) := by
      change Integrable (fun t : ℝ => rbK q 1 t) (volume.restrict (Ioi 0))
      have heq : (fun t : ℝ => rbK q 1 t) = (fun t => rbC q * (t ^ (-q) / (1+t))) := by
        funext t
        simp only [rbK,rbG,Real.one_rpow,mul_one]
      rw [heq]
      exact (rbBaseBeta q hq hq1).const_mul (rbC q)
    have hi := hi0.mono_set
      (show Ioc (0:ℝ) (y/d) ⊆ Ioi 0 from fun _ hx => hx.1)
    rw [← he, rbKScaleInt q hq hq1 hd measurableSet_Ioc (fun _ ht => ht.1),
      ← ofReal_integral_eq_lintegral_ofReal hi hnn]
    unfold rogozinPhi
    rw [if_neg (not_lt.mpr (div_nonneg hy hd.le))]
    simp only [rbK, rbG, Real.one_rpow, mul_one, integral_const_mul, rbC]
  rw [rbPhi p a y hp hp1 ha hy]
  apply lintegral_congr
  intro t
  congr 1
  unfold rbK rbC rbG
  ring
