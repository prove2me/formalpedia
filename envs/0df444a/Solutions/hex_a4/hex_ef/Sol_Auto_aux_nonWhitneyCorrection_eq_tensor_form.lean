-- Prove2me | solution 1 for Auto.aux_nonWhitneyCorrection_eq_tensor_form
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:58:04.271214+00:00
-- url     : https://prove2.me/submissions/955fcd1b-67f6-4afc-9f25-f2eee1d4badc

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
theorem _root_.solution
    (phi0 phi1 : SchwartzMap ℝ ℝ) (a : ℤ → ℝ) (j : ℤ) :
    aux_nonWhitneyCorrection phi0 phi1 a j =
      fun v =>
        tensorSquare (fun x => aux_windowRescale phi0 (a (j - 1)) x -
          aux_windowRescale phi1 (a j) x) v -
        (tensorSquare (aux_windowRescale phi0 (a (j - 1))) v -
          tensorSquare (aux_windowRescale phi0 (a j)) v) := by
  funext v
  simp [aux_nonWhitneyCorrection, aux_nonWhitneyKernel, aux_oneScaleWindowKernel]
end Auto
