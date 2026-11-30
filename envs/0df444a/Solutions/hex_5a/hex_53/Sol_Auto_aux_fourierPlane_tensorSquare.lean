-- Prove2me | solution 1 for Auto.aux_fourierPlane_tensorSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:10:53.533178+00:00
-- url     : https://prove2.me/submissions/8d9669fb-bc3e-40b5-8027-df11882111f5

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_69.hex_5d.Thm_Auto_aux_fourierPlane_tensor


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (f : ℝ → ℝ) (xi eta : ℝ) :
    aux_fourierPlane (tensorSquare f) (xi, eta) =
      aux_fourierReal f xi * aux_fourierReal f eta := by
  change aux_fourierPlane (fun v : RealPlane => f v.1 * f v.2) (xi, eta) = _
  exact aux_fourierPlane_tensor f f xi eta
end Auto
