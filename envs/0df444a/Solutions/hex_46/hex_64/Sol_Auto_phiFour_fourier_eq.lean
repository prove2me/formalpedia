-- Prove2me | solution 1 for Auto.phiFour_fourier_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:52:59.62702+00:00
-- url     : https://prove2.me/submissions/1becc059-f7aa-476a-bf49-4e4b51e14960

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_ef.hex_88.Thm_Auto_aux_thetaPrimitive_fourier_complex_const_mul
public import Theorems.hex_4e.hex_98.Thm_Auto_aux_phiFour_fourier_translate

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
      (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) xi =
      ((2 : ℝ) ^ k : ℂ) *
        Real.fourierChar (-(xi * (2 : ℝ) ^ (-k))) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi := by
  unfold windowBasedBumpFunctions.phiFour
  rw [show (fun x : ℝ =>
      (((2 : ℝ) ^ k * windowBasedBumpFunctions.thetaTilde b
        (x - (2 : ℝ) ^ (-k)) : ℝ) : ℂ)) =
      fun x : ℝ => ((2 : ℝ) ^ k : ℂ) *
        (windowBasedBumpFunctions.thetaTilde b (x - (2 : ℝ) ^ (-k)) : ℂ) by
        funext x
        push_cast
        ring,
    aux_thetaPrimitive_fourier_complex_const_mul]
  calc
    ((2 : ℝ) ^ k : ℂ) * FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b
          (x - (2 : ℝ) ^ (-k)) : ℂ)) xi =
      ((2 : ℝ) ^ k : ℂ) *
        (Real.fourierChar (-(xi * (2 : ℝ) ^ (-k))) •
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi) := by
          rw [aux_phiFour_fourier_translate
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))
            ((2 : ℝ) ^ (-k)) xi]
    _ = _ := by
      rw [Circle.smul_def, smul_eq_mul]
      ring
end Auto
