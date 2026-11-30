-- Prove2me | solution 1 for Auto.constantRhoKernelsReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:26:20.850003+00:00
-- url     : https://prove2.me/submissions/92501bfa-89b0-40aa-ac1a-60e104406391

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a5.hex_7c.Thm_Auto_aux_C_fourScaleGaussianKernel_two_lt_value
public import Theorems.hex_da.hex_1e.Thm_Auto_aux_C_meanFourScaleGaussianKernel_two_lt_value


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution : C_rhoKernelsReduction < (2 : ℝ) ^ (66 : ℕ) := by
  have hmean : C_meanFourScaleGaussianKernel 2 < 20397963318112 :=
    aux_C_meanFourScaleGaussianKernel_two_lt_value
  have hfour : C_fourScaleGaussianKernel 2 < 637436354528 :=
    aux_C_fourScaleGaussianKernel_two_lt_value
  unfold C_rhoKernelsReduction
  calc
    (2 : ℝ) ^ 21 * (C_meanFourScaleGaussianKernel 2 + C_fourScaleGaussianKernel 2) <
        (2 : ℝ) ^ 21 * (20397963318112 + 637436354528) :=
      mul_lt_mul_of_pos_left (add_lt_add hmean hfour) (by positivity)
    _ < (2 : ℝ) ^ 66 := by norm_num
end Auto
