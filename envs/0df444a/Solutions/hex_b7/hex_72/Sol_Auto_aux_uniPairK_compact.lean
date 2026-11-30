-- Prove2me | solution 1 for Auto.aux_uniPairK_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:22:59.132018+00:00
-- url     : https://prove2.me/submissions/5c5d2048-bf38-41a9-a8f3-fe3b1dba66b7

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
theorem _root_.solution : HasCompactSupport aux_uniPairK := by
  exact aux_uniPairKappa.hasCompactSupport_normed
end Auto
