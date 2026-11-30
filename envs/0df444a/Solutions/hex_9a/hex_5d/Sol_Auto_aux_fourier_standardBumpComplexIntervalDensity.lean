-- Prove2me | solution 1 for Auto.aux_fourier_standardBumpComplexIntervalDensity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:59.715429+00:00
-- url     : https://prove2.me/submissions/57019160-2de6-4b33-ab83-a26a689ff82b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3b.hex_50.Thm_Auto_aux_fourier_standardBumpComplexIntervalIndicator_sinc
public import Theorems.hex_a8.hex_45.Thm_Auto_aux_standardBump_fourier_const_mul

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r x : ℝ) (hr : 0 < r) :
    𝓕 (fun t : ℝ => (2 * r : ℂ)⁻¹ * aux_standardBumpComplexIntervalIndicator r t) x =
      (Real.sinc (2 * Real.pi * r * x) : ℂ) := by
  rw [aux_standardBump_fourier_const_mul,
    aux_fourier_standardBumpComplexIntervalIndicator_sinc r x hr.le]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  field_simp
end Auto
