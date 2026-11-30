-- Prove2me | solution 2 for Auto.aux_exp_pi_lt_81
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:52:33.6331+00:00
-- url     : https://prove2.me/submissions/dc173967-bd6f-4ac9-a9cd-232ffa49d880

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8e.hex_f4.Thm_Auto_aux_exp_one_lt_three

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution : Real.exp Real.pi < 81 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  calc
    Real.exp Real.pi < Real.exp 4 := (Real.exp_lt_exp).mpr hpi
    _ = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ < 3 ^ 4 :=
      pow_lt_pow_left₀ aux_exp_one_lt_three (Real.exp_pos _).le (by norm_num)
    _ = 81 := by norm_num
end Auto
