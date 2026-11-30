-- Prove2me | solution 1 for Auto.aux_whitneyProduct_planeEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:27:03.808551+00:00
-- url     : https://prove2.me/submissions/bb1e02b0-1c39-41e5-90b7-923a05136071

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
theorem _root_.solution (u : EuclideanSpace ℝ (Fin 2)) :
    aux_whitneyProduct_planeEquiv u = (u 0, u 1) := by
  simp [aux_whitneyProduct_planeEquiv]
end Auto
