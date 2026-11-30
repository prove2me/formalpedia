-- Prove2me | solution 1 for Kyprianou.Ch06.gammaRealMomentGeneratingFunction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:37:33.07004+00:00
-- url     : https://prove2.me/submissions/714b3f0f-45f4-4f41-b315-5d252fb52480

import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
set_option autoImplicit false

/-- Real gamma moment-generating function throughout its open half-line of convergence. -/
theorem solution (a p : Real) (ha : 0 < a) (hp : 0 < p) (r : Real) (hr : r < p) :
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
