-- Prove2me | solution 1 for Auto.aux_rhoKernelsReduction_lt_three_fifths_two_pow_66
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:44:09.920817+00:00
-- url     : https://prove2.me/submissions/729ae37c-04ea-4812-81d1-5a8919322e41

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_7b.hex_cb.Thm_Auto_aux_rhoKernelsReduction_lt_numeric

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    C_rhoKernelsReduction < (3 / 5 : ℝ) * (2 : ℝ) ^ (66 : ℕ) := by
  calc
    C_rhoKernelsReduction < (44114430494276321280 : ℝ) :=
      aux_rhoKernelsReduction_lt_numeric
    _ < (3 / 5 : ℝ) * (2 : ℝ) ^ (66 : ℕ) := by norm_num
end Auto
