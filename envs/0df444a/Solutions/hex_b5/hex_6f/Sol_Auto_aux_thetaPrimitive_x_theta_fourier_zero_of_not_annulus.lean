-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_x_theta_fourier_zero_of_not_annulus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:22.47236+00:00
-- url     : https://prove2.me/submissions/7b7f1012-2e95-4f0a-9c9d-9d65392e1426

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_ef.hex_88.Thm_Auto_aux_thetaPrimitive_fourier_complex_const_mul
public import Theorems.hex_9a.hex_37.Thm_Auto_aux_thetaPrimitive_theta_fourier_deriv
public import Theorems.hex_b7.hex_96.Thm_Auto_aux_thetaPrimitive_theta_fourier_deriv_zero_of_not_annulus

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (xi : ℝ) (hxi : xi ∉ aux_frequencyAnnulus) :
    FourierTransform.fourier
      (fun x : ℝ => (x * windowBasedBumpFunctions.theta b x : ℂ)) xi = 0 := by
  have hd := congrFun (aux_thetaPrimitive_theta_fourier_deriv b) xi
  rw [aux_thetaPrimitive_theta_fourier_deriv_zero_of_not_annulus b xi hxi] at hd
  rw [show (fun x : ℝ => (-2 * Real.pi * Complex.I * (x : ℂ)) *
      (windowBasedBumpFunctions.theta b x : ℂ)) =
      fun x : ℝ => (-2 * Real.pi * Complex.I) *
        ((x * windowBasedBumpFunctions.theta b x : ℝ) : ℂ) by
          funext x
          push_cast
          ring,
    aux_thetaPrimitive_fourier_complex_const_mul] at hd
  have hresult : FourierTransform.fourier
      (fun x : ℝ => ((x * windowBasedBumpFunctions.theta b x : ℝ) : ℂ)) xi = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_left (by
      apply mul_ne_zero
      · apply mul_ne_zero
        · norm_num
        · exact_mod_cast Real.pi_ne_zero
      · exact Complex.I_ne_zero)
  have heq : (fun x : ℝ => (x : ℂ) * (windowBasedBumpFunctions.theta b x : ℂ)) =
      fun x : ℝ => ((x * windowBasedBumpFunctions.theta b x : ℝ) : ℂ) := by
    funext x
    push_cast
    ring
  rw [heq]
  exact hresult
end Auto
