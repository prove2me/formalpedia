-- Prove2me | solution 1 for Auto.aux_rho_cfour_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:22:14.628341+00:00
-- url     : https://prove2.me/submissions/021d3ca9-6b1a-471e-8212-d0d6eb499420

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) : 0 ≤ C_fourScaleGaussianKernel N := by
  unfold C_fourScaleGaussianKernel C_smoothDecay2
  apply add_nonneg
  · apply mul_nonneg
    · apply mul_nonneg <;> positivity
    · exact (aux_C_gaussianBumpEstimate_nonneg 0).trans (le_max_left _ _)
  · apply mul_nonneg
    · positivity
    · exact (aux_C_secondGaussianEstimate_nonneg 0).trans (le_max_left _ _)
end Auto
