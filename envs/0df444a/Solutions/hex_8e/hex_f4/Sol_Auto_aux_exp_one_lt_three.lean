-- Prove2me | solution 1 for Auto.aux_exp_one_lt_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:50:50.862765+00:00
-- url     : https://prove2.me/submissions/6ac9e411-fe28-4718-aa56-9a00ff141907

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
theorem _root_.solution : Real.exp 1 < 3 := by
  calc
    Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    _ < 3 := by norm_num
end Auto
