-- Prove2me | solution 1 for Auto.aux_phiFour_fourier_translate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:25:56.669872+00:00
-- url     : https://prove2.me/submissions/5a2009a6-1bc1-425b-95b2-d7be4dc9d3ef

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (f : ℝ → ℂ) (a xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => f (x - a)) xi =
      Real.fourierChar (-(xi * a)) • FourierTransform.fourier f xi := by
  change FourierTransform.fourier (f ∘ fun x : ℝ => x + (-a)) xi = _
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
      (f ∘ fun x : ℝ => x + (-a)) xi =
    Real.fourierChar (-(xi * a)) •
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f xi
  simpa using congrFun
    (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ ℝ) f (-a)) xi
end Auto
