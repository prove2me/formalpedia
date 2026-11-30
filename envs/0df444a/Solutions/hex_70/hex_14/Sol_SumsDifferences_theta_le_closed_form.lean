-- Prove2me | solution 1 for SumsDifferences.theta_le_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:02:21.273944+00:00
-- url     : https://prove2.me/submissions/a4dd02ee-d9eb-493b-8648-f90655dddb17

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Theorems.hex_42.hex_5e.Thm_SumsDifferences_lamSup_le_closed_form
public import Theorems.hex_17.hex_11.Thm_SumsDifferences_one_le_lamSup
public import Theorems.hex_29.hex_6f.Thm_SumsDifferences_theta_le_two_sub_inv_lamSup


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution : theta ≤ (13524 * exp 1 - 7359) / (9451 * exp 1 - 3286) := by
  have hE := Real.exp_one_gt_d9
  have h1 := theta_le_two_sub_inv_lamSup
  have h2 := lamSup_le_closed_form
  have h0 : (0 : ℝ) < lamSup := lt_of_lt_of_le one_pos one_le_lamSup
  have h3 : 1 / ((9451 * exp 1 - 3286) / (5378 * exp 1 + 787)) ≤ 1 / lamSup :=
    one_div_le_one_div_of_le h0 h2
  have e : 2 - 1 / ((9451 * exp 1 - 3286) / (5378 * exp 1 + 787))
      = (13524 * exp 1 - 7359) / (9451 * exp 1 - 3286) := by
    have h4 : (9451 * exp 1 - 3286) ≠ 0 := by linarith
    have h5 : (5378 * exp 1 + 787) ≠ 0 := by linarith
    field_simp
    ring
  linarith
end SumsDifferences
