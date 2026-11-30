-- Prove2me | solution 1 for SumDifferenceResults.theta_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:25:06.31218+00:00
-- url     : https://prove2.me/submissions/cc54f74d-ff06-44dd-acb6-4c0ef4fcf6d6

module
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Definitions.hex_58.hex_1b.Def_SumDifference_Solution
public import Theorems.hex_70.hex_14.Thm_SumsDifferences_theta_le_closed_form


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumDifferenceResults
namespace SumDifferenceResults
theorem _root_.solution :
    theta ≤ (13524 * Real.exp 1 - 7359) / (9451 * Real.exp 1 - 3286) := by
  change SumsDifferences.theta ≤
    (13524 * Real.exp 1 - 7359) / (9451 * Real.exp 1 - 3286)
  exact SumsDifferences.theta_le_closed_form
end SumDifferenceResults
