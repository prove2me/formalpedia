-- Prove2me | solution 1 for Kyprianou.Ch06.gammaComplexMomentGeneratingFunction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:46:21.384134+00:00
-- url     : https://prove2.me/submissions/ffd815af-ee11-4253-94f5-b3990b7099ab

import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
set_option autoImplicit false

/-- Real gamma moment-generating function throughout its open half-line of convergence. -/
private theorem localGammaReal (a p : Real) (ha : 0 < a) (hp : 0 < p) (r : Real) (hr : r < p) :
    Integrable (fun x : Real => Real.exp (r*x)) (gammaMeasure a p) ∧
    mgf id (gammaMeasure a p) r = (p/(p-r)) ^ a := by
  have hpr : 0 < p-r := sub_pos.mpr hr
  have hcoef : 0 < (p/(p-r)) ^ a := Real.rpow_pos_of_pos (div_pos hp hpr) _
  let c := (p/(p-r)) ^ a
  have hpdf (x : Real) :
      gammaPDFReal a p x * Real.exp (r*x) = c * gammaPDFReal a (p-r) x := by
    by_cases hx : 0 ≤ x
    · simp only [gammaPDFReal, if_pos hx, c, Real.div_rpow hp.le hpr.le]
      rw [mul_assoc, mul_assoc, ← Real.exp_add]
      have he : -(p*x)+r*x = -((p-r)*x) := by ring
      rw [he]
      field_simp [Real.rpow_pos_of_pos hpr a |>.ne', Real.Gamma_pos_of_pos ha |>.ne']
    · simp [gammaPDFReal,hx]
  have hpdfint (b : Real) (hb : 0 < b) : (∫ x, gammaPDFReal a b x) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (gammaPDFReal_nonneg ha hb)) (by fun_prop)]
    change (∫⁻ x, gammaPDF a b x).toReal = 1
    rw [lintegral_gammaPDF_eq_one ha hb, ENNReal.toReal_one]
  have heq : mgf id (gammaMeasure a p) r = c := by
    unfold mgf gammaMeasure
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (gammaPDF a p) from (measurable_gammaPDFReal a p).ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) ]
    simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hp _),
      smul_eq_mul, id_eq]
    simp_rw [hpdf]
    rw [integral_const_mul,hpdfint (p-r) hpr,mul_one]
  refine ⟨?_, heq⟩
  by_contra hn
  have hz : mgf id (gammaMeasure a p) r = 0 := mgf_undef hn
  exact hcoef.ne' (heq.symm.trans hz)

open scoped Topology

/-- Complex gamma moment generating function on the full domain of convergence. -/
theorem solution (a p : Real) (ha : 0 < a) (hp : 0 < p) (z : Complex) (hz : z.re < p) :
    complexMGF id (gammaMeasure a p) z = ((p : Complex) / ((p : Complex)-z)) ^ (a : Complex) := by
  let U : Set Complex := {z | z.re < p}
  let g : Complex → Complex := fun z => ((p : Complex) / ((p : Complex)-z)) ^ (a : Complex)
  have hU : IsOpen U := isOpen_Iio.preimage Complex.continuous_re
  have hpre : IsPreconnected U := (convex_Iio p).linear_preimage Complex.reLm |>.isPreconnected
  have hsubset : Set.Iio p ⊆ interior (integrableExpSet id (gammaMeasure a p)) :=
    interior_maximal (fun r hr => (localGammaReal a p ha hp r hr).1) isOpen_Iio
  have hF : AnalyticOnNhd Complex (complexMGF id (gammaMeasure a p)) U :=
    analyticOnNhd_complexMGF.mono (fun z hz => hsubset hz)
  have hden (z : Complex) (hz : z ∈ U) : (p : Complex)-z ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    exact (ne_of_gt (sub_pos.mpr (show z.re < p from hz))) h
  have hslit (z : Complex) (hz : z ∈ U) :
      (p : Complex) / ((p : Complex)-z) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero,
      Complex.sub_re]
    exact div_pos (mul_pos hp (sub_pos.mpr hz)) (Complex.normSq_pos.mpr (hden z hz))
  have hg : AnalyticOnNhd Complex g U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    apply DifferentiableOn.cpow_const
    · exact DifferentiableOn.div (differentiableOn_const (p : Complex)) (DifferentiableOn.sub (differentiableOn_const (p : Complex)) differentiableOn_id) hden
    · exact hslit
  have hreal (r : Real) (hr : r < p) :
      complexMGF id (gammaMeasure a p) (r : Complex) = g (r : Complex) := by
    rw [complexMGF_ofReal, (localGammaReal a p ha hp r hr).2]
    dsimp [g]
    rw [Complex.ofReal_cpow (div_nonneg hp.le (sub_nonneg.mpr hr.le))]
    push_cast
    rfl
  have hfreq : ∃ᶠ z : Complex in 𝓝[≠] 0,
      complexMGF id (gammaMeasure a p) z = g z := by
    rw [frequently_iff_seq_forall]
    let r : Nat → Real := fun n => -(1 / ((n : Real)+1))
    have hr (n : Nat) : r n < 0 := by dsimp [r]; exact neg_neg_of_pos (by positivity)
    have hlim : Tendsto r atTop (𝓝 0) := by
      have h : Tendsto (fun n : Nat => (1 : Real) / ((n : Real)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [r, neg_zero] using h.neg
    refine ⟨fun n => (r n : Complex), ?_, fun n => hreal (r n) (lt_trans (hr n) hp)⟩
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [Function.comp_def, Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hlim, ?_⟩
    exact Eventually.of_forall fun n => by
      simpa using (hr n).ne
  have heq := hF.eqOn_of_preconnected_of_frequently_eq hg hpre
    (z₀ := (0 : Complex)) (by simpa [U] using hp) hfreq
  exact heq hz
