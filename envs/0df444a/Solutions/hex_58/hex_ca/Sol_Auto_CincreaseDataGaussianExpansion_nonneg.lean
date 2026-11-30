-- Prove2me | solution 1 for Auto.CincreaseDataGaussianExpansion_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:01:39.217574+00:00
-- url     : https://prove2.me/submissions/de0b7e5a-cebe-414f-bd29-e9a10748d4cb

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_65.hex_e5.Thm_Auto_CrhoReduction_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    0 ≤ C_increaseDataGaussianExpansion := by
  unfold C_increaseDataGaussianExpansion C_increaseDataBracketDomination
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg (by positivity) CrhoReduction_nonneg)
end Auto
