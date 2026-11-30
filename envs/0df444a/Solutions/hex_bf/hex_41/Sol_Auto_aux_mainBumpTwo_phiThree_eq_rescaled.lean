-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_phiThree_eq_rescaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:06:26.575742+00:00
-- url     : https://prove2.me/submissions/30c0d2aa-e4a8-4c88-91d1-f2668e18eb59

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
theorem _root_.solution (b : windowBasedBumpFunctions)
    (k : ℤ) :
    windowBasedBumpFunctions.phiThree b k =
      fun x ↦ (2 : ℝ) ^ k * aux_oneRescaled ((2 : ℝ) ^ (-k))
        (windowBasedBumpFunctions.phiZero b k) x := by
  funext x
  rfl
end Auto
