-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.primitive_integration_by_parts_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:54.51439+00:00
-- url     : https://prove2.me/submissions/3a83937e-32bd-4839-97c7-af627c40846a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_e8.hex_5c.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_primitive_integration_by_parts

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (rho g : ℝ → ℝ)
    (hrho : Continuous rho) (hg : ∀ x : ℝ, DifferentiableAt ℝ g x)
    (hgint : Integrable g) (C_rho C_R : ℝ)
    (hrhoBound : ∀ x : ℝ, |rho x| ≤ C_rho)
    (hRBound : ∀ x : ℝ, |∫ q : ℝ in (0 : ℝ)..x, rho q| ≤ C_R)
    (hprimitiveDeriv : Integrable (fun x : ℝ =>
      (∫ q : ℝ in (0 : ℝ)..x, rho q) * fderiv ℝ g x 1)) :
    (∫ x : ℝ, rho x * g x) =
      -∫ x : ℝ, (∫ q : ℝ in (0 : ℝ)..x, rho q) * fderiv ℝ g x 1 := by
  have hprimeg : Integrable (fun x : ℝ => rho x * g x) := by
    have hmajor : Integrable (fun x : ℝ => C_rho * |g x|) := by
      simpa [Real.norm_eq_abs] using hgint.norm.const_mul C_rho
    refine hmajor.mono'
      (hrho.aestronglyMeasurable.mul hgint.aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hrhoBound x) (abs_nonneg _)
  let R : ℝ → ℝ := fun x => ∫ q : ℝ in (0 : ℝ)..x, rho q
  have hRderiv (x : ℝ) : HasDerivAt R (rho x) x := by
    exact (hrho.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hRcont : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hRderiv x).continuousAt
  have hprimitive : Integrable (fun x : ℝ => R x * g x) := by
    have hmajor : Integrable (fun x : ℝ => C_R * |g x|) := by
      simpa [Real.norm_eq_abs] using hgint.norm.const_mul C_R
    refine hmajor.mono'
      (hRcont.aestronglyMeasurable.mul hgint.aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hRBound x) (abs_nonneg _)
  exact primitive_integration_by_parts rho g hrho hg hprimeg hprimitiveDeriv
    (by simpa [R] using hprimitive)
end Auto.aux_caseTwo.ScratchCase2Fourier
