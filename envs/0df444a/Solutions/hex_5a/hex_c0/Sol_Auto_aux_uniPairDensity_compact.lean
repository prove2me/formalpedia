-- Prove2me | solution 1 for Auto.aux_uniPairDensity_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:48:34.763135+00:00
-- url     : https://prove2.me/submissions/6545699b-af7f-43d7-acbf-96b766f92a45

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_dd.hex_1c.Thm_Auto_aux_uniPairDensity_support

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : HasCompactSupport aux_uniPairDensity := by
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc aux_uniPairDensity_support
end Auto
