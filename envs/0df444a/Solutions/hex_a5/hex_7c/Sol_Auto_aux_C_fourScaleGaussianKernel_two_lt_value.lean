-- Prove2me | solution 1 for Auto.aux_C_fourScaleGaussianKernel_two_lt_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:47:29.125986+00:00
-- url     : https://prove2.me/submissions/abe8d027-df06-462e-bb85-5acd84cd39fa

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_16.hex_65.Thm_Auto_constantGaussianBumpEstimate
public import Theorems.hex_b2.hex_cd.Thm_Auto_aux_C_secondGaussianEstimate_two_lt_value
public import Theorems.hex_6f.hex_08.Thm_Auto_constantSecondGaussianEstimate

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    C_fourScaleGaussianKernel 2 < 637436354528 := by
  have hG0 : C_gaussianBumpEstimate 0 < 81 :=
    (constantGaussianBumpEstimate 0).2.1
  have hG2 : C_gaussianBumpEstimate 2 < 124 :=
    (constantGaussianBumpEstimate 2).2.2.2.1
  have hS0 : C_secondGaussianEstimate 0 < (2 : ℝ) ^ 16 :=
    (constantSecondGaussianEstimate 0).2.1
  have hS2 : C_secondGaussianEstimate 2 < 159359088384 :=
    aux_C_secondGaussianEstimate_two_lt_value
  have hGmax : max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate 2) < 124 := by
    apply max_lt
    · exact hG0.trans (by norm_num)
    · exact hG2
  have hSmax : max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate 2) <
      159359088384 := by
    apply max_lt
    · exact hS0.trans (by norm_num)
    · exact hS2
  rw [C_fourScaleGaussianKernel, C_smoothDecay2]
  calc
    2 * (2 : ℝ) ^ 2 * max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate 2) +
        (2 : ℝ) ^ 2 * max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate 2) <
        2 * (2 : ℝ) ^ 2 * 124 + (2 : ℝ) ^ 2 * 159359088384 :=
      add_lt_add
        (mul_lt_mul_of_pos_left hGmax (by positivity))
        (mul_lt_mul_of_pos_left hSmax (by positivity))
    _ = 637436354528 := by norm_num
end Auto
