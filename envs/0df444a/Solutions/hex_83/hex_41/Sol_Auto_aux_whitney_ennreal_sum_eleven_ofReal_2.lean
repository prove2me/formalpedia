-- Prove2me | solution 2 for Auto.aux_whitney_ennreal_sum_eleven_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:19:57.889129+00:00
-- url     : https://prove2.me/submissions/be0675c0-f0f7-4b5c-b710-05be7f274c96

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (C : ℝ) :
    (∑ _ : Fin 11, ENNReal.ofReal C) = ENNReal.ofReal (11 * C) := by
  rw [Finset.sum_const]
  norm_num [ENNReal.ofReal_mul]
end Auto
