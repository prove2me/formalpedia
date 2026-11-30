-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpEstimate_zero_lt_81
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:41:10.750125+00:00
-- url     : https://prove2.me/submissions/14a02465-67a7-4e4f-bcc7-ea00e78d2c84

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b0.hex_a3.Thm_Auto_aux_exp_pi_lt_81
public import Theorems.hex_ea.hex_6a.Thm_Auto_aux_C_gaussianBumpEstimate_zero_eq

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
    C_gaussianBumpEstimate 0 < 81 := by
  rw [aux_C_gaussianBumpEstimate_zero_eq]
  exact aux_exp_pi_lt_81
end Auto
