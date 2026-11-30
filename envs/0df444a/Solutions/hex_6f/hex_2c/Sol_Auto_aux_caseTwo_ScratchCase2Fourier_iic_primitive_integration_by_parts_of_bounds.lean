-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.iic_primitive_integration_by_parts_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:48.199772+00:00
-- url     : https://prove2.me/submissions/77f93a4b-56ca-4546-b198-27aabe0ba893

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_eb.hex_8a.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_iic_primitive_integration_by_parts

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
    (hrho : Continuous rho) (hrhoInt : Integrable rho)
    (hg : ∀ x : ℝ, DifferentiableAt ℝ g x) (hgint : Integrable g)
    (C_rho C_P : ℝ) (hrhoBound : ∀ x : ℝ, |rho x| ≤ C_rho)
    (hPBound : ∀ x : ℝ, |∫ q : ℝ in Set.Iic x, rho q| ≤ C_P)
    (hprimitiveDeriv : Integrable (fun x : ℝ =>
      (∫ q : ℝ in Set.Iic x, rho q) * fderiv ℝ g x 1)) :
    (∫ x : ℝ, rho x * g x) =
      -∫ x : ℝ, (∫ q : ℝ in Set.Iic x, rho q) * fderiv ℝ g x 1 := by
  have hprimeg : Integrable (fun x : ℝ => rho x * g x) := by
    have hmajor : Integrable (fun x : ℝ => C_rho * |g x|) := by
      simpa [Real.norm_eq_abs] using hgint.norm.const_mul C_rho
    refine hmajor.mono'
      (hrho.aestronglyMeasurable.mul hgint.aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hrhoBound x) (abs_nonneg _)
  let P : ℝ → ℝ := fun x => ∫ q : ℝ in Set.Iic x, rho q
  let R : ℝ → ℝ := fun x => ∫ q : ℝ in (0 : ℝ)..x, rho q
  have hP_eq (x : ℝ) : P x = P 0 + R x := by
    have h := intervalIntegral.integral_Iic_sub_Iic (f := rho)
      (a := (0 : ℝ)) (b := x) hrhoInt.integrableOn hrhoInt.integrableOn
    dsimp [P, R]
    linarith
  have hRderiv (x : ℝ) : HasDerivAt R (rho x) x := by
    exact (hrho.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hPderiv (x : ℝ) : HasDerivAt P (rho x) x := by
    have hsum := (hasDerivAt_const (x := x) (c := P 0)).add (hRderiv x)
    have heq : P =ᶠ[nhds x] ((fun _ : ℝ => P 0) + R) := by
      filter_upwards [] with y
      exact hP_eq y
    have hmain := hsum.congr_of_eventuallyEq heq
    simpa using hmain
  have hPcont : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hPderiv x).continuousAt
  have hprimitive : Integrable (fun x : ℝ => P x * g x) := by
    have hmajor : Integrable (fun x : ℝ => C_P * |g x|) := by
      simpa [Real.norm_eq_abs] using hgint.norm.const_mul C_P
    refine hmajor.mono'
      (hPcont.aestronglyMeasurable.mul hgint.aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hPBound x) (abs_nonneg _)
  exact iic_primitive_integration_by_parts (rho := rho) (g := g) hrho hrhoInt hg hprimeg
    hprimitiveDeriv (by simpa only [P] using hprimitive)
end Auto.aux_caseTwo.ScratchCase2Fourier
