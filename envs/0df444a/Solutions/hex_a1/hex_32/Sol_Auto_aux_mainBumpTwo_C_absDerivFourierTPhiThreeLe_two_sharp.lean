-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:46.862699+00:00
-- url     : https://prove2.me/submissions/4e463209-f9b6-4764-a00d-6e2ebe3000bf

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    C_absDerivFourierTPhiThreeLe 2 <
      (41 / 64 : ℝ) * (2 : ℝ) ^ 41 := by
  set_option exponentiation.threshold 1000 in
    norm_num [C_absDerivFourierTPhiThreeLe, C_absDerivFourierPhiThreeLe,
      C_uniPair]
end Auto
