-- Prove2me | solution 1 for Auto.constantTPhiThreeDerivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:22.926509+00:00
-- url     : https://prove2.me/submissions/58191494-53b4-4bf9-aa55-010ae05c5bb9

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution :
    C_absDerivFourierTPhiThreeLe 0 < (2 : ℝ) ^ 20 ∧
    C_absDerivFourierTPhiThreeLe 1 < (2 : ℝ) ^ 37 ∧
    C_absDerivFourierTPhiThreeLe 2 < (2 : ℝ) ^ 41 := by
  norm_num [C_absDerivFourierTPhiThreeLe,
    C_absDerivFourierPhiThreeLe, Auto.C_uniPair]
end Auto
