-- Prove2me | solution 1 for Auto.aux_uniPairProfile_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:31:20.521244+00:00
-- url     : https://prove2.me/submissions/e276c013-9240-4f1c-9b78-c2aeceefc5f7

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_99.hex_71.Thm_Auto_aux_uniPairK_even
public import Theorems.hex_e9.hex_28.Thm_Auto_aux_standardBumpFiniteDensity_even


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    aux_uniPairProfile (-x) = aux_uniPairProfile x := by
  apply MeasureTheory.convolution_neg_of_neg_eq (ContinuousLinearMap.mul ℝ ℝ)
  · exact Filter.Eventually.of_forall fun y => aux_standardBumpFiniteDensity_even 4 y
  · exact Filter.Eventually.of_forall fun y => aux_uniPairK_even y
end Auto
