-- Prove2me | solution 1 for Auto.CincreaseDataReduction_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:02:38.644075+00:00
-- url     : https://prove2.me/submissions/e0e5253c-9bd6-4578-86fa-ccc32437443d

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_58.hex_ca.Thm_Auto_CincreaseDataGaussianExpansion_nonneg
public import Theorems.hex_9d.hex_b0.Thm_Auto_aux_C_inductPositiveTermsTheorem_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution : 0 ≤ C_increaseDataReduction := by
  unfold C_increaseDataReduction
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    aux_C_inductPositiveTermsTheorem_pos.le) CincreaseDataGaussianExpansion_nonneg)
    (by positivity)
end Auto
