-- Prove2me | solution 2 for Auto.aux_reduction_mixed_dichotomy_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:41:00.044824+00:00
-- url     : https://prove2.me/submissions/78ddd991-4a2d-46a1-b578-ca79f41c9557

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_42.hex_ec.Thm_Auto_aux_reduction_mixed_dichotomy

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (w0 w1 : ℝ) :
    |Real.sqrt 2 * w0| ≤ 3 * |w0 + w1| ∨
      |w0 - w1| ≤ 3 * |w1| := by
  rcases aux_reduction_mixed_dichotomy w0 (-w1) with h | h
  · right
    simpa [sub_eq_add_neg] using h
  · left
    simpa [sub_eq_add_neg] using h
end Auto
