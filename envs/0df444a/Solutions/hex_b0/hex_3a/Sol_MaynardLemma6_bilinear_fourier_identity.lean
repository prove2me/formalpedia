-- Prove2me | solution 1 for MaynardLemma6.bilinear_fourier_identity
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T13:45:28.501194+00:00
-- url     : https://prove2.me/submissions/23bf23b8-1b8c-4634-b950-2239afb459d2

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_cf.hex_fe.Def_MaynardLemma6Fourier

set_option autoImplicit false

/-!
# The scalar and bilinear Fourier--Laplace identities in Maynard's (6.15)

This file uses the inverse Fourier convention of Maynard, *Large gaps between
primes*, arXiv:1408.5110v2, (6.6) and (6.15).  All analytic side conditions
are explicit integrability hypotheses.
-/

namespace MaynardLemma6

open scoped ComplexConjugate
open MeasureTheory Set

/-- The one-dimensional exponential integral used for the denominator in
(6.15). -/
lemma integral_exp_neg_two_add_I_mul (η : ℝ) :
    ∫ t : ℝ in Set.Ioi 0,
        Complex.exp (-(2 + Complex.I * (η : ℂ)) * (t : ℂ)) =
      (2 + Complex.I * (η : ℂ))⁻¹ := by
  rw [integral_exp_mul_complex_Ioi (by simp)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

/-- Differentiation under the integral for the damped inverse Fourier
transform.  The second hypothesis is precisely the absolute integrability of
the weighted frequency amplitude needed for the derivative. -/
theorem hasDerivAt_fourierLaplace (f : ℝ → ℂ) (hf : Integrable f)
    (hfweighted : Integrable (fun ξ : ℝ => frequency ξ * f ξ))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fourierLaplace f)
      (-(∫ ξ : ℝ, frequency ξ *
        Complex.exp (-(frequency ξ) * (t : ℂ)) * f ξ)) t := by
  let F : ℝ → ℝ → ℂ := fun s ξ =>
    Complex.exp (-(frequency ξ) * (s : ℂ)) * f ξ
  let F' : ℝ → ℝ → ℂ := fun s ξ =>
    -(frequency ξ) * Complex.exp (-(frequency ξ) * (s : ℂ)) * f ξ
  let bound : ℝ → ℝ := fun ξ => Real.exp (-(t / 2)) * ‖frequency ξ * f ξ‖
  have hmeas (s : ℝ) : AEStronglyMeasurable (F s) := by
    have hc : Continuous fun ξ : ℝ =>
        Complex.exp (-(frequency ξ) * (s : ℂ)) := by
      unfold frequency
      fun_prop
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hnorm (s : ℝ) (hs : t / 2 < s) (ξ : ℝ) :
      ‖F' s ξ‖ ≤ bound ξ := by
    have hexp : Real.exp (-s) ≤ Real.exp (-(t / 2)) := by
      exact Real.exp_le_exp.mpr (by linarith)
    dsimp [F', bound, frequency]
    simp only [norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-(1 + Complex.I * (ξ : ℂ)) * (s : ℂ)).re = -s := by simp
    rw [hre]
    calc
      ‖1 + Complex.I * (ξ : ℂ)‖ * Real.exp (-s) * ‖f ξ‖ =
          Real.exp (-s) * (‖1 + Complex.I * (ξ : ℂ)‖ * ‖f ξ‖) := by ring
      _ ≤ Real.exp (-(t / 2)) * (‖1 + Complex.I * (ξ : ℂ)‖ * ‖f ξ‖) :=
        mul_le_mul_of_nonneg_right hexp (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hFint : Integrable (F t) := by
    apply Integrable.mono' (hf.norm.const_mul (Real.exp (-t))) (hmeas t)
    filter_upwards [] with ξ
    dsimp [F, frequency]
    simp only [norm_mul, Complex.norm_exp]
    have hre : (-(1 + Complex.I * (ξ : ℂ)) * (t : ℂ)).re = -t := by simp
    rw [hre]
  have hderiv (s : ℝ) (ξ : ℝ) :
      HasDerivAt (fun u : ℝ => F u ξ) (F' s ξ) s := by
    have hbase : HasDerivAt (fun u : ℝ => -(frequency ξ) * (u : ℂ))
        (-(frequency ξ)) s := by
      simpa only [id_eq, mul_one, Complex.ofReal_one] using
        (hasDerivAt_id s).ofReal_comp.const_mul (-(frequency ξ))
    dsimp [F, F']
    convert hbase.cexp.mul_const (f ξ) using 1
    · rfl
    · ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := t) (s := Set.Ioi (t / 2))
    (Ioi_mem_nhds (by linarith))
    (Filter.Eventually.of_forall hmeas) hFint
    (by
      have hc : Continuous fun ξ : ℝ =>
          -(frequency ξ) * Complex.exp (-(frequency ξ) * (t : ℂ)) := by
        unfold frequency
        fun_prop
      exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ s hs => hnorm s hs ξ)
    (hfweighted.norm.const_mul (Real.exp (-(t / 2))))
    (Filter.Eventually.of_forall fun ξ s _hs => hderiv s ξ)).2
  have hval : (∫ ξ : ℝ, F' t ξ) =
      -(∫ ξ : ℝ, frequency ξ *
        Complex.exp (-(frequency ξ) * (t : ℂ)) * f ξ) := by
    calc
      (∫ ξ : ℝ, F' t ξ) = ∫ ξ : ℝ, -(frequency ξ *
          Complex.exp (-(frequency ξ) * (t : ℂ)) * f ξ) := by
        apply integral_congr_ae
        filter_upwards [] with ξ
        dsimp [F']
        ring
      _ = _ := integral_neg _
  rw [hval] at hmain
  change HasDerivAt (fun n : ℝ => ∫ ξ : ℝ,
    Complex.exp (-(frequency ξ) * (n : ℂ)) * f ξ)
    (-(∫ ξ : ℝ, frequency ξ *
      Complex.exp (-(frequency ξ) * (t : ℂ)) * f ξ)) t
  exact hmain

/-- Exponential integral on the positive half-line for a complex coefficient
with positive real part. -/
lemma integral_exp_neg_of_re_pos (a : ℂ) (ha : 0 < a.re) :
    ∫ t : ℝ in Set.Ioi 0, Complex.exp (-a * (t : ℂ)) = a⁻¹ := by
  rw [integral_exp_mul_complex_Ioi (a := -a) (by simpa using neg_lt_zero.mpr ha)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

/-- The integrand whose integral is minus the derivative of
`fourierLaplace`. -/
noncomputable def derivativeIntegrand (f : ℝ → ℂ) (t ξ : ℝ) : ℂ :=
  frequency ξ * Complex.exp (-(frequency ξ) * (t : ℂ)) * f ξ

/-- The derivative of the damped inverse Fourier transform for positive `t`. -/
noncomputable def derivativeTransform (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  -(∫ ξ : ℝ, derivativeIntegrand f t ξ)

/-- Restatement of `hasDerivAt_fourierLaplace` using
`derivativeTransform`. -/
theorem hasDerivAt_fourierLaplace' (f : ℝ → ℂ) (hf : Integrable f)
    (hfweighted : Integrable (fun ξ : ℝ => frequency ξ * f ξ))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fourierLaplace f) (derivativeTransform f t) t := by
  simpa only [derivativeTransform, derivativeIntegrand] using
    hasDerivAt_fourierLaplace f hf hfweighted ht

/-- Algebraic product formula underlying the double Laplace integral. -/
lemma derivativeIntegrand_mul (f₁ f₂ : ℝ → ℂ) (t ξ η : ℝ) :
    derivativeIntegrand f₁ t ξ * derivativeIntegrand f₂ t η =
      Complex.exp (-(pairFrequency ξ η) * (t : ℂ)) *
        ((frequency ξ * f₁ ξ) * (frequency η * f₂ η)) := by
  have he : Complex.exp (-(frequency ξ) * (t : ℂ)) *
      Complex.exp (-(frequency η) * (t : ℂ)) =
        Complex.exp (-(pairFrequency ξ η) * (t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    unfold frequency pairFrequency
    push_cast
    ring
  calc
    derivativeIntegrand f₁ t ξ * derivativeIntegrand f₂ t η =
        (Complex.exp (-(frequency ξ) * (t : ℂ)) *
          Complex.exp (-(frequency η) * (t : ℂ))) *
          ((frequency ξ * f₁ ξ) * (frequency η * f₂ η)) := by
            dsimp [derivativeIntegrand]
            ring
    _ = _ := by rw [he]

/-- The exact bilinear kernel identity (6.15), in the inverse Fourier
normalization of Maynard's (6.6).  The hypotheses are precisely those needed
for derivative-domination and absolute convergence of the triple integral. -/
theorem bilinear_fourier_identity_aux (f₁ f₂ : ℝ → ℂ)
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hw₁ : Integrable (fun ξ : ℝ => frequency ξ * f₁ ξ))
    (hw₂ : Integrable (fun ξ : ℝ => frequency ξ * f₂ ξ)) :
    (∫ ξ : ℝ, ∫ η : ℝ,
      (frequency ξ * frequency η) / pairFrequency ξ η * f₁ ξ * f₂ η) =
      ∫ t : ℝ in Set.Ioi 0,
        deriv (fourierLaplace f₁) t * deriv (fourierLaplace f₂) t := by
  let w₁ : ℝ → ℂ := fun ξ => frequency ξ * f₁ ξ
  let w₂ : ℝ → ℂ := fun ξ => frequency ξ * f₂ ξ
  let A : ℝ → (ℝ × ℝ) → ℂ := fun t z =>
    Complex.exp (-(pairFrequency z.1 z.2) * (t : ℂ)) * (w₁ z.1 * w₂ z.2)
  let E : ℝ × (ℝ × ℝ) → ℂ := fun p =>
    Complex.exp (-(2 : ℂ) * (p.1 : ℂ)) * (w₁ p.2.1 * w₂ p.2.2)
  have hw : Integrable (fun z : ℝ × ℝ => w₁ z.1 * w₂ z.2)
      (volume.prod volume) := by
    exact hw₁.mul_prod hw₂
  have hexp : Integrable (fun t : ℝ => Complex.exp (-(2 : ℂ) * (t : ℂ)))
      (volume.restrict (Set.Ioi 0)) := by
    exact integrableOn_exp_mul_complex_Ioi (a := -(2 : ℂ)) (by simp) 0
  have hE : Integrable E
      ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) := by
    exact hexp.mul_prod hw
  have hAmeas : AEStronglyMeasurable (Function.uncurry A)
      ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) := by
    have hphase : Continuous (fun p : ℝ × (ℝ × ℝ) =>
        Complex.exp (-(pairFrequency p.2.1 p.2.2) * (p.1 : ℂ))) := by
      unfold pairFrequency
      fun_prop
    change AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) =>
      Complex.exp (-(pairFrequency p.2.1 p.2.2) * (p.1 : ℂ)) *
        (w₁ p.2.1 * w₂ p.2.2))
      ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume))
    exact hphase.aestronglyMeasurable.mul hw.aestronglyMeasurable.comp_snd
  have hAint : Integrable (Function.uncurry A)
      ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) := by
    apply Integrable.mono' hE.norm hAmeas
    filter_upwards [] with p
    dsimp [A, E, Function.uncurry]
    simp only [norm_mul, Complex.norm_exp]
    have hreA : (-(pairFrequency p.2.1 p.2.2) * (p.1 : ℂ)).re = -2 * p.1 := by
      simp [pairFrequency]
    have hreE : (-(2 : ℂ) * (p.1 : ℂ)).re = -2 * p.1 := by simp
    rw [hreA, hreE]
  have hpoint (ξ η : ℝ) :
      (∫ t : ℝ in Set.Ioi 0, A t (ξ, η)) =
        (frequency ξ * frequency η) / pairFrequency ξ η * f₁ ξ * f₂ η := by
    calc
      (∫ t : ℝ in Set.Ioi 0, A t (ξ, η)) =
          ∫ t : ℝ in Set.Ioi 0, Complex.exp (-(pairFrequency ξ η) * (t : ℂ)) *
            (w₁ ξ * w₂ η) := by rfl
      _ = (∫ t : ℝ in Set.Ioi 0, Complex.exp (-(pairFrequency ξ η) * (t : ℂ))) *
            (w₁ ξ * w₂ η) := by rw [integral_mul_const]
      _ = (pairFrequency ξ η)⁻¹ * (w₁ ξ * w₂ η) := by
        rw [integral_exp_neg_of_re_pos _ (by simp [pairFrequency])]
      _ = (frequency ξ * frequency η) / pairFrequency ξ η * f₁ ξ * f₂ η := by
        dsimp [w₁, w₂, frequency]
        ring
  calc
    (∫ ξ : ℝ, ∫ η : ℝ,
        (frequency ξ * frequency η) / pairFrequency ξ η * f₁ ξ * f₂ η) =
        ∫ ξ : ℝ, ∫ η : ℝ, ∫ t : ℝ in Set.Ioi 0, A t (ξ, η) := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      apply integral_congr_ae
      filter_upwards [] with η
      exact (hpoint ξ η).symm
    _ = ∫ z : ℝ × ℝ, (∫ t : ℝ in Set.Ioi 0, A t z) ∂(volume.prod volume) := by
      exact (integral_prod _ hAint.integral_prod_right).symm
    _ = ∫ t : ℝ in Set.Ioi 0, (∫ z : ℝ × ℝ, A t z ∂(volume.prod volume)) := by
      exact (integral_integral_swap hAint).symm
    _ = ∫ t : ℝ in Set.Ioi 0,
        (∫ ξ : ℝ, derivativeIntegrand f₁ t ξ) *
          (∫ η : ℝ, derivativeIntegrand f₂ t η) := by
      apply integral_congr_ae
      filter_upwards [] with t
      calc
        (∫ z : ℝ × ℝ, A t z ∂(volume.prod volume)) =
            ∫ z : ℝ × ℝ, derivativeIntegrand f₁ t z.1 * derivativeIntegrand f₂ t z.2
              ∂(volume.prod volume) := by
          apply integral_congr_ae
          filter_upwards [] with z
          rw [derivativeIntegrand_mul]
        _ = _ := integral_prod_mul _ _
    _ = ∫ t : ℝ in Set.Ioi 0, derivativeTransform f₁ t * derivativeTransform f₂ t := by
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp [derivativeTransform]
      ring
    _ = ∫ t : ℝ in Set.Ioi 0,
        deriv (fourierLaplace f₁) t * deriv (fourierLaplace f₂) t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [(hasDerivAt_fourierLaplace' f₁ hf₁ hw₁ ht).deriv,
        (hasDerivAt_fourierLaplace' f₂ hf₂ hw₂ ht).deriv]

end MaynardLemma6

#print axioms MaynardLemma6.integral_exp_neg_two_add_I_mul
#print axioms MaynardLemma6.hasDerivAt_fourierLaplace
#print axioms MaynardLemma6.integral_exp_neg_of_re_pos
#print axioms MaynardLemma6.hasDerivAt_fourierLaplace'
#print axioms MaynardLemma6.derivativeIntegrand_mul
#print axioms MaynardLemma6.bilinear_fourier_identity_aux

open MaynardLemma6 MeasureTheory Set

/-- Direct-submission form of the exact identity (6.15). -/
theorem solution (f₁ f₂ : ℝ → ℂ)
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hw₁ : Integrable (fun ξ : ℝ => frequency ξ * f₁ ξ))
    (hw₂ : Integrable (fun ξ : ℝ => frequency ξ * f₂ ξ)) :
    (∫ ξ : ℝ, ∫ η : ℝ,
      (frequency ξ * frequency η) / pairFrequency ξ η * f₁ ξ * f₂ η) =
      ∫ t : ℝ in Set.Ioi 0,
        deriv (fourierLaplace f₁) t * deriv (fourierLaplace f₂) t  :=
  MaynardLemma6.bilinear_fourier_identity_aux f₁ f₂ hf₁ hf₂ hw₁ hw₂

#print axioms solution
