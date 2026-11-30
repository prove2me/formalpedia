-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_tilde_fourier_zero_of_not_annulus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:59.884748+00:00
-- url     : https://prove2.me/submissions/ee2f3b2e-0b96-4948-848c-87899ef3608e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_d6.hex_b4.Thm_Auto_aux_thetaPrimitive_tilde_fourier_deriv

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (xi : ℝ) (hxi : xi ∉ aux_frequencyAnnulus)
    (hxi0 : xi ≠ 0) :
    FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi = 0 := by
  have hthetaSupp : Function.support (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.theta b x : ℂ))) ⊆ aux_frequencyAnnulus :=
    (bumpBasic b).1
  have hthetaZero : FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.theta b x : ℂ)) xi = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    exact hxi (hthetaSupp hmem)
  rw [aux_thetaPrimitive_tilde_fourier_deriv b] at hthetaZero
  change (2 * Real.pi * Complex.I * (xi : ℂ)) *
      FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi = 0 at hthetaZero
  apply (mul_eq_zero.mp hthetaZero).resolve_left
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num
      · exact_mod_cast Real.pi_ne_zero
    · exact Complex.I_ne_zero
  · exact_mod_cast hxi0
end Auto
