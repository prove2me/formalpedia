-- Prove2me | solution 1 for SumDifferenceResults.pair_exponent_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:02:21.743456+00:00
-- url     : https://prove2.me/submissions/82a6dab9-4fe9-4c87-8922-f2757e760c26

module
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Definitions.hex_58.hex_1b.Def_SumDifference_Solution
public import Theorems.hex_42.hex_5e.Thm_SumsDifferences_lamSup_le_closed_form


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumDifferenceResults
namespace SumDifferenceResults
theorem _root_.solution :
    pairExponent ≤ (9451 * Real.exp 1 - 3286) / (5378 * Real.exp 1 + 787) := by
  change SumsDifferences.lamSup ≤
    (9451 * Real.exp 1 - 3286) / (5378 * Real.exp 1 + 787)
  exact SumsDifferences.lamSup_le_closed_form
end SumDifferenceResults
