-- Prove2me | solution 1 for Auto.aux_standardBump_fourier_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:15:55.849299+00:00
-- url     : https://prove2.me/submissions/1727fd62-f345-4ab4-8c4e-100c0cc6b6d3

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    𝓕 (fun t => c * f t) x = c * 𝓕 f x := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  rw [← MeasureTheory.integral_const_mul]
  congr with t
  ring
end Auto
