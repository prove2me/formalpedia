-- Prove2me | solution 1 for Auto.aux_fourierInv_even_of_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:22:06.56813+00:00
-- url     : https://prove2.me/submissions/7bd54743-8f0d-4015-bc27-23874409ba66

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (H : ℝ → ℂ)
    (heven : ∀ x : ℝ, H (-x) = H x) (x : ℝ) :
    FourierTransformInv.fourierInv H (-x) = FourierTransformInv.fourierInv H x := by
  have hfourier : FourierTransform.fourier H (-x) = FourierTransform.fourier H x := by
    change FourierTransform.fourier H ((LinearIsometryEquiv.neg ℝ) x) = _
    rw [← Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) H x]
    apply Real.fourier_congr_ae
    filter_upwards [] with y
    simpa [Function.comp_def] using heven y
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  simpa only [neg_neg] using hfourier.symm
end Auto
