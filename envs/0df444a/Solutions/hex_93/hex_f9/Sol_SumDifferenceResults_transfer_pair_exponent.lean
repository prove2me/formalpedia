-- Prove2me | solution 1 for SumDifferenceResults.transfer_pair_exponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:55:14.947972+00:00
-- url     : https://prove2.me/submissions/d3dfd532-0f01-48d3-8715-0b855725fa23

module
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Definitions.hex_58.hex_1b.Def_SumDifference_Solution
public import Theorems.hex_29.hex_6f.Thm_SumsDifferences_theta_le_two_sub_inv_lamSup


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumDifferenceResults
namespace SumDifferenceResults
theorem _root_.solution : theta ≤ 2 - 1 / pairExponent := by
  change SumsDifferences.theta ≤ 2 - 1 / SumsDifferences.lamSup
  exact SumsDifferences.theta_le_two_sub_inv_lamSup
end SumDifferenceResults
