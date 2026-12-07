-- Prove2me | solution 3 for Auto.aux_whitney_ennreal_sum_eleven_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:26.857697+00:00
-- url     : https://prove2.me/submissions/81e0b2de-54bf-44fa-b858-4d3619990282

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
theorem solution (C : ℝ) :
    (∑ _ : Fin 11, ENNReal.ofReal C) = ENNReal.ofReal (11 * C) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
