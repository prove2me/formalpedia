-- Prove2me | solution 1 for Auto.phiFour_fourier_pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:00:37.442657+00:00
-- url     : https://prove2.me/submissions/167516ae-1687-495a-9d01-e6f3a42feb0e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_46.hex_64.Thm_Auto_phiFour_fourier_eq
public import Theorems.hex_fd.hex_22.Thm_Auto_aux_fourierChar_neg_mul_self

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ)
    (xi : ℝ) :
    FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) xi *
      FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) (-xi) =
      (((2 : ℝ) ^ (2 * k) : ℝ) : ℂ) *
        FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (-xi) := by
  rw [phiFour_fourier_eq, phiFour_fourier_eq]
  have hphase :
      (Real.fourierChar (-(xi * (2 : ℝ) ^ (-k))) : ℂ) *
        Real.fourierChar (-((-xi) * (2 : ℝ) ^ (-k))) = 1 := by
    convert aux_fourierChar_neg_mul_self (xi * (2 : ℝ) ^ (-k)) using 1; ring_nf
  have hscale : ((2 : ℝ) ^ k : ℂ) * ((2 : ℝ) ^ k : ℂ) =
      (((2 : ℝ) ^ (2 * k) : ℝ) : ℂ) := by
        push_cast
        calc
          (2 : ℂ) ^ k * (2 : ℂ) ^ k = (2 : ℂ) ^ (k + k) :=
            (zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0) k k).symm
          _ = (2 : ℂ) ^ (2 * k) := by
            congr 1
            ring
  calc
    ((2 : ℝ) ^ k : ℂ) *
        Real.fourierChar (-(xi * (2 : ℝ) ^ (-k))) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi *
          (((2 : ℝ) ^ k : ℂ) *
            Real.fourierChar (-((-xi) * (2 : ℝ) ^ (-k))) *
            FourierTransform.fourier
              (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (-xi)) =
      (((2 : ℝ) ^ k : ℂ) * ((2 : ℝ) ^ k : ℂ)) *
        ((Real.fourierChar (-(xi * (2 : ℝ) ^ (-k))) : ℂ) *
          Real.fourierChar (-((-xi) * (2 : ℝ) ^ (-k)))) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (-xi) := by ring
    _ = (((2 : ℝ) ^ (2 * k) : ℝ) : ℂ) *
        ((Real.fourierChar (-(xi * (2 : ℝ) ^ (-k))) : ℂ) *
          Real.fourierChar (-((-xi) * (2 : ℝ) ^ (-k)))) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (-xi) := by
      rw [hscale]
    _ = _ := by rw [hphase]; ring
end Auto
