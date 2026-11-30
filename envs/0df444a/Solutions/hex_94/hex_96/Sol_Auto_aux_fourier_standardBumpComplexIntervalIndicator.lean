-- Prove2me | solution 1 for Auto.aux_fourier_standardBumpComplexIntervalIndicator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:59.108806+00:00
-- url     : https://prove2.me/submissions/f162effd-7eed-48e0-bfbf-197efdbecddf

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9b.hex_d9.Thm_Auto_aux_intervalIndicatorFourier_eq_two_mul_sinc
public import Theorems.hex_3b.hex_50.Thm_Auto_aux_fourier_standardBumpComplexIntervalIndicator_sinc

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r x : ℝ) (hr : 0 ≤ r) :
    𝓕 (aux_standardBumpComplexIntervalIndicator r) x =
      (aux_intervalIndicatorFourier r x : ℂ) := by
  rw [aux_fourier_standardBumpComplexIntervalIndicator_sinc r x hr,
    aux_intervalIndicatorFourier_eq_two_mul_sinc]
  norm_cast
end Auto
