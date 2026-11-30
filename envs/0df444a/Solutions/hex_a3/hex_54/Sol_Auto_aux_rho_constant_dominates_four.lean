-- Prove2me | solution 1 for Auto.aux_rho_constant_dominates_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:38:03.162719+00:00
-- url     : https://prove2.me/submissions/f99b9018-0434-4c37-a8ef-dd961efb22d7

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_be.hex_36.Thm_Auto_aux_rho_cmean_nonneg
public import Theorems.hex_ac.hex_db.Thm_Auto_aux_rho_cfour_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    (2 : ℝ) ^ 18 * C_fourScaleGaussianKernel 2 ≤ C_rhoKernelsReduction := by
  have hmean := aux_rho_cmean_nonneg 2
  have hfour := aux_rho_cfour_nonneg 2
  calc
    (2 : ℝ) ^ 18 * C_fourScaleGaussianKernel 2 ≤
        (2 : ℝ) ^ 21 * C_fourScaleGaussianKernel 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) hfour
    _ ≤ (2 : ℝ) ^ 21 *
        (C_meanFourScaleGaussianKernel 2 + C_fourScaleGaussianKernel 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmean) (by positivity)
    _ = C_rhoKernelsReduction := rfl
end Auto
