-- Prove2me | solution 1 for SYK.GaussianConcentration.gaussianReal_stein
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:15.552432+00:00
-- url     : https://prove2.me/submissions/1e2eac0b-c557-40ef-b5dc-1bb05c14206d

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Theorems.hex_8c.hex_c3.Thm_SYK_GaussianConcentration_integrable_exp_abs_gaussianReal
section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
namespace SYK.GaussianConcentration
private lemma hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  have hfun : gaussianPDFReal 0 1 = fun y => (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
    ext y
    simp [gaussianPDFReal]
  have h : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x :=
    ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by
      norm_num
      ring)
  simp only [hfun]
  exact (h.exp.const_mul (√(2 * Real.pi))⁻¹).congr_deriv (by ring)
private lemma integrable_gaussianPDFReal_mul {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
  simpa only [toReal_gaussianPDF, smul_eq_mul] using hf
end SYK.GaussianConcentration
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution (g g' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg'cont : Continuous g')
    (C c : ℝ) (hgbound : ∀ x, |g x| ≤ C * Real.exp (c * |x|))
    (hg'bound : ∀ x, |g' x| ≤ C * Real.exp (c * |x|)) :
    ∫ x, x * g x ∂(gaussianReal 0 1) = ∫ x, g' x ∂(gaussianReal 0 1) := by
  have hgcont : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hI_g : Integrable g (gaussianReal 0 1) :=
    ((integrable_exp_abs_gaussianReal c).const_mul C).mono' hgcont.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hgbound x)
  have hI_g' : Integrable g' (gaussianReal 0 1) :=
    ((integrable_exp_abs_gaussianReal c).const_mul C).mono' hg'cont.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hg'bound x)
  have hI_xg : Integrable (fun x => x * g x) (gaussianReal 0 1) := by
    refine ((integrable_exp_abs_gaussianReal (c + 1)).const_mul C).mono' (by fun_prop)
      (ae_of_all _ fun x => ?_)
    have hx : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
    calc ‖x * g x‖ = |x| * |g x| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ Real.exp |x| * (C * Real.exp (c * |x|)) :=
        mul_le_mul hx (hgbound x) (abs_nonneg _) (Real.exp_nonneg _)
      _ = C * Real.exp ((c + 1) * |x|) := by
        rw [add_mul, one_mul, Real.exp_add]
        ring
  -- Write both sides as Lebesgue integrals against the density `φ` and integrate by parts
  -- with `u = g` and `v = φ`, using `φ' = -x φ`.
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g) (v := gaussianPDFReal 0 1) (u' := g') (v' := fun x => -(x * gaussianPDFReal 0 1 x))
    (fun x _ => hg x) (fun x _ => hasDerivAt_gaussianPDFReal_zero_one x)
    ((integrable_gaussianPDFReal_mul hI_xg).neg.congr (ae_of_all _ fun x => by
      simp only [Pi.mul_apply, Pi.neg_apply]
      ring))
    ((integrable_gaussianPDFReal_mul hI_g').congr (ae_of_all _ fun x => by
      simp only [Pi.mul_apply]
      ring))
    ((integrable_gaussianPDFReal_mul hI_g).congr (ae_of_all _ fun x => by
      simp only [Pi.mul_apply]
      ring))
  calc ∫ x, gaussianPDFReal 0 1 x * (x * g x)
      = -∫ x, g x * -(x * gaussianPDFReal 0 1 x) := by
        rw [← integral_neg]
        congr 1
        ext x
        ring
    _ = ∫ x, gaussianPDFReal 0 1 x * g' x := by
        rw [key, neg_neg]
        congr 1
        ext x
        ring
end SYK.GaussianConcentration
