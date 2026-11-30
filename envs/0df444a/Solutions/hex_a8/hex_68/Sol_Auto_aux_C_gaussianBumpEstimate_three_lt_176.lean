-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpEstimate_three_lt_176
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:30.317506+00:00
-- url     : https://prove2.me/submissions/aa5689da-69e6-4df7-bd04-427c3f060e01

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b0.hex_a3.Thm_Auto_aux_exp_pi_lt_81
public import Theorems.hex_4e.hex_e7.Thm_Auto_aux_inv_pi_lt_third
public import Theorems.hex_9f.hex_69.Thm_Auto_aux_inv_two_pi_sq_lt_one_18
public import Theorems.hex_c5.hex_54.Thm_Auto_aux_inv_eight_pi_cube_lt_one_216
public import Theorems.hex_bd.hex_23.Thm_Auto_aux_C_gaussianBumpEstimate_three_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    C_gaussianBumpEstimate 3 < 176 := by
  rw [aux_C_gaussianBumpEstimate_three_eq]
  have hbracket : 1 + 3 * Real.pi⁻¹ + 3 * (2 * Real.pi ^ 2)⁻¹ +
      (8 * Real.pi ^ 3)⁻¹ < (469 / 216 : ℝ) := by
    nlinarith [aux_inv_pi_lt_third, aux_inv_two_pi_sq_lt_one_18,
      aux_inv_eight_pi_cube_lt_one_216]
  have hpos : 0 < 1 + 3 * Real.pi⁻¹ + 3 * (2 * Real.pi ^ 2)⁻¹ +
      (8 * Real.pi ^ 3)⁻¹ := by positivity
  calc
    Real.exp Real.pi * (1 + 3 * Real.pi⁻¹ + 3 * (2 * Real.pi ^ 2)⁻¹ +
        (8 * Real.pi ^ 3)⁻¹) <
      81 * (1 + 3 * Real.pi⁻¹ + 3 * (2 * Real.pi ^ 2)⁻¹ +
        (8 * Real.pi ^ 3)⁻¹) :=
      mul_lt_mul_of_pos_right aux_exp_pi_lt_81 hpos
    _ < 81 * (469 / 216 : ℝ) := mul_lt_mul_of_pos_left hbracket (by norm_num)
    _ < 176 := by norm_num
end Auto
