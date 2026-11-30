-- Prove2me | solution 1 for SYK.GaussianChaos.creation_ibp_of_expProductBounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:04:11.886865+00:00
-- url     : https://prove2.me/submissions/4b9348b5-bd1b-40f1-9c48-eedc05895d4e

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_7a.hex_34.Thm_SYK_GaussianChaos_coordDeriv_eq_fderiv
public import Theorems.hex_d8.hex_42.Thm_SYK_GaussianChaos_coordDeriv_mul
public import Theorems.hex_96.hex_31.Thm_SYK_GaussianChaos_continuous_coordDeriv
public import Theorems.hex_04.hex_77.Thm_SYK_GaussianChaos_integrable_of_euclidean_expBound
public import Theorems.hex_ac.hex_39.Thm_SYK_GaussianChaos_integrable_coord_mul_of_euclidean_expBound
public import Theorems.hex_e5.hex_a3.Thm_SYK_GaussianConcentration_pi_gaussian_stein_coord

section
public section
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem coord_stein_of_expGrowth
    (h : (ι → ℝ) → ℝ) (i : ι) (hh : ContDiff ℝ 1 h)
    (C c : ℝ)
    (hhb : ∀ g, |h g| ≤ C * Real.exp (c * ∑ j, |g j|))
    (hdb : ∀ g, |coordDeriv i h g| ≤ C * Real.exp (c * ∑ j, |g j|)) :
    (∫ g, g i * h g ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
      ∫ g, coordDeriv i h g ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hdb' : ∀ g, |(fderiv ℝ h g) (Pi.single i 1)| ≤
      C * Real.exp (c * ∑ j, |g j|) := by
    intro g
    simpa [coordDeriv_eq_fderiv i hh g] using hdb g
  simpa only [← coordDeriv_eq_fderiv i hh] using
    SYK.GaussianConcentration.pi_gaussian_stein_coord h i hh C c hhb hdb'
omit [DecidableEq ι] in
/-- The bound for the Euclidean norm used for the disorder vector
in the manuscript. -/
private theorem euclidean_norm_le_sum_abs (g : ι → ℝ) :
    ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ ≤ ∑ j, |g j| := by
  classical
  have hsum : (WithLp.toLp 2 g : EuclideanSpace ℝ ι) =
      ∑ j, EuclideanSpace.single j (g j) := by
    ext i
    simp
  calc
    ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ =
        ‖∑ j, EuclideanSpace.single j (g j)‖ := congrArg norm hsum
    _ ≤ ∑ j, ‖EuclideanSpace.single j (g j)‖ := norm_sum_le _ _
    _ = ∑ j, |g j| := by simp
private theorem coord_stein_of_euclidean_expGrowth
    (h : (ι → ℝ) → ℝ) (i : ι) (hh : ContDiff ℝ 1 h)
    (C c : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hhb : ∀ g, |h g| ≤ C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖))
    (hdb : ∀ g, |coordDeriv i h g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    (∫ g, g i * h g ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
      ∫ g, coordDeriv i h g ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hbound (g : ι → ℝ) :
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) ≤
        C * Real.exp (c * ∑ j, |g j|) := by
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (euclidean_norm_le_sum_abs g) hc)
  exact coord_stein_of_expGrowth h i hh C c
    (fun g => (hhb g).trans (hbound g))
    (fun g => (hdb g).trans (hbound g))
private theorem creation_ibp_of_expGrowth
    (i : ι) (φ ψ : (ι → ℝ) → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (C c : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hhb : ∀ g, |φ g * ψ g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖))
    (hdb : ∀ g, |coordDeriv i (fun x => φ x * ψ x) g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖))
    (hA : Integrable (fun g => g i * (φ g * ψ g))
      (Measure.pi fun _ : ι => gaussianReal 0 1))
    (hB : Integrable (fun g => coordDeriv i φ g * ψ g)
      (Measure.pi fun _ : ι => gaussianReal 0 1))
    (hD : Integrable (fun g => φ g * coordDeriv i ψ g)
      (Measure.pi fun _ : ι => gaussianReal 0 1)) :
    (∫ g, creation i φ g * ψ g ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
      ∫ g, φ g * coordDeriv i ψ g ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  let γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  let A : (ι → ℝ) → ℝ := fun g => g i * (φ g * ψ g)
  let B : (ι → ℝ) → ℝ := fun g => coordDeriv i φ g * ψ g
  let D : (ι → ℝ) → ℝ := fun g => φ g * coordDeriv i ψ g
  have hstein : (∫ g, A g ∂γ) = ∫ g, B g + D g ∂γ := by
    simpa only [γ, A, B, D, coordDeriv_mul i hφ hψ] using
      coord_stein_of_euclidean_expGrowth
        (fun g => φ g * ψ g) i (hφ.mul hψ) C c hc hC hhb hdb
  calc
    (∫ g, creation i φ g * ψ g ∂γ) = ∫ g, A g - B g ∂γ := by
      congr 1
      funext g
      simp [A, B, creation]
      ring
    _ = (∫ g, A g ∂γ) - ∫ g, B g ∂γ := integral_sub hA hB
    _ = (∫ g, B g + D g ∂γ) - ∫ g, B g ∂γ := by rw [hstein]
    _ = ∫ g, D g ∂γ := by rw [integral_add hB hD]; ring
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution
    (i : ι) (φ ψ : (ι → ℝ) → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (C c : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h0 : ∀ g, |φ g * ψ g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖))
    (h1 : ∀ g, |coordDeriv i φ g * ψ g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖))
    (h2 : ∀ g, |φ g * coordDeriv i ψ g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    (∫ g, creation i φ g * ψ g ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
      ∫ g, φ g * coordDeriv i ψ g ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have h0' : ∀ g, |φ g * ψ g| ≤
      (2 * C) * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
    intro g
    have he : 0 ≤ Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) :=
      Real.exp_nonneg _
    nlinarith [h0 g]
  have hd' : ∀ g, |coordDeriv i (fun x => φ x * ψ x) g| ≤
      (2 * C) * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
    intro g
    rw [coordDeriv_mul i hφ hψ g]
    exact (abs_add_le _ _).trans (by nlinarith [h1 g, h2 g])
  have hA : Integrable (fun g => g i * (φ g * ψ g))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_coord_mul_of_euclidean_expBound
      (fun g => φ g * ψ g) (hφ.continuous.mul hψ.continuous) i C c hc hC h0
  have hB : Integrable (fun g => coordDeriv i φ g * ψ g)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_of_euclidean_expBound _
      ((continuous_coordDeriv i hφ).mul hψ.continuous) C c hc hC h1
  have hD : Integrable (fun g => φ g * coordDeriv i ψ g)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_of_euclidean_expBound _
      (hφ.continuous.mul (continuous_coordDeriv i hψ)) C c hc hC h2
  exact creation_ibp_of_expGrowth i φ ψ hφ hψ (2 * C) c hc (by positivity)
    h0' hd' hA hB hD
end SYK.GaussianChaos
