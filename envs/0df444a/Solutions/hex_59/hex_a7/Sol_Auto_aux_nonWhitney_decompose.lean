-- Prove2me | solution 1 for Auto.aux_nonWhitney_decompose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:44:37.450142+00:00
-- url     : https://prove2.me/submissions/6f22f30b-3caa-4731-86b1-2b3337a9daf1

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
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ)
    (a : ℤ → ℝ) :
    aux_nonWhitneySequence phi0 phi1 a =
      fun j => aux_oneScaleWindowSequence phi0 a j +
        aux_liftPlaneKernel (aux_nonWhitneyCorrection phi0 phi1 a j) := by
  funext j y
  change aux_nonWhitneyKernel phi0 phi1 a j (y.1 0, y.2 0) =
    aux_oneScaleWindowKernel phi0 a j (y.1 0, y.2 0) +
      aux_nonWhitneyCorrection phi0 phi1 a j (y.1 0, y.2 0)
  change aux_nonWhitneyKernel phi0 phi1 a j (y.1 0, y.2 0) =
    aux_oneScaleWindowKernel phi0 a j (y.1 0, y.2 0) +
      (aux_nonWhitneyKernel phi0 phi1 a j (y.1 0, y.2 0) -
        aux_oneScaleWindowKernel phi0 a j (y.1 0, y.2 0))
  ring
end Auto
