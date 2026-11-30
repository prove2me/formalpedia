-- Prove2me | solution 1 for Auto.aux_rho_cmean_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:22:07.313236+00:00
-- url     : https://prove2.me/submissions/fa998963-39d9-4e11-b6c0-9719d65be90c

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) : 0 ≤ C_meanFourScaleGaussianKernel N := by
  unfold C_meanFourScaleGaussianKernel
  apply add_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · norm_num
      · unfold C_meanValueBumpEstimate
        positivity
    · exact (aux_C_gaussianBumpEstimate_nonneg 0).trans
        (aux_le_maxUpTo C_gaussianBumpEstimate (Nat.zero_le _))
  · apply mul_nonneg
    · apply mul_nonneg
      · norm_num
      · unfold C_meanValueBumpEstimate
        positivity
    · have hzero : 0 ≤ (2 : ℝ) ^ 0 * C_secondGaussianEstimate 0 := by
        simpa using aux_C_secondGaussianEstimate_nonneg 0
      exact hzero.trans
        (aux_le_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l)
          (Nat.zero_le _))
end Auto
