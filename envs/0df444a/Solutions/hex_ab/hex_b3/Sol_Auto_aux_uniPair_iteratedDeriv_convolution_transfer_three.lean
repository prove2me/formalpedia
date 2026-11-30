-- Prove2me | solution 1 for Auto.aux_uniPair_iteratedDeriv_convolution_transfer_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:00:53.772382+00:00
-- url     : https://prove2.me/submissions/db9fa9a9-9f44-4ad9-b49a-065ecb544531

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_a4.hex_f1.Thm_Auto_aux_uniPair_derivative_transfer

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (f : ℝ → ℝ)
    (hfcompact : HasCompactSupport f) (hfsmooth : ContDiff ℝ 3 f) (m : ℕ) (hm : m ≤ 3) :
    iteratedDeriv m (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK) =
      iteratedDeriv m f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK := by
  have hf1 : ContDiff ℝ 1 f := hfsmooth.of_le (by norm_num)
  have hEq1 : deriv (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK) =
      deriv f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK := by
    funext x
    exact (aux_uniPair_derivative_transfer f hfcompact hf1 x).deriv
  have hfsmooth' : ContDiff ℝ (2 + 1) f := by norm_num; exact hfsmooth
  have hfderiv2 : ContDiff ℝ 2 (deriv f) := hfsmooth'.deriv'
  have hEq2 : deriv (deriv (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK)) =
      deriv (deriv f) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK := by
    rw [hEq1]
    funext x
    exact (aux_uniPair_derivative_transfer (deriv f) hfcompact.deriv
      (hfderiv2.of_le (by norm_num)) x).deriv
  have hfderiv2' : ContDiff ℝ (1 + 1) (deriv f) := by norm_num; exact hfderiv2
  have hfderivderiv1 : ContDiff ℝ 1 (deriv (deriv f)) := hfderiv2'.deriv'
  have hEq3 : deriv (deriv (deriv (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK))) =
      deriv (deriv (deriv f)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK := by
    rw [hEq2]
    funext x
    exact (aux_uniPair_derivative_transfer (deriv (deriv f)) hfcompact.deriv.deriv
      hfderivderiv1 x).deriv
  interval_cases m
  · simp
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hEq1
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hEq2
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hEq3
end Auto
