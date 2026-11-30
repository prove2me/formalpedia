-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_fourier_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:10:12.941564+00:00
-- url     : https://prove2.me/submissions/3b914702-59c1-4b45-a9f6-c18ca6002e2a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_bf.hex_5a.Thm_Auto_thetaTildeFourier_deriv_bound


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (m : ℕ) (hm : m ≤ 3) (xi : ℝ) :
    ‖iteratedDeriv m (aux_leftBumpOneShortTwo_fourier b) xi‖ ≤
      (2 : ℝ) ^ 14 * C_uniPair := by
  simpa [aux_leftBumpOneShortTwo_fourier] using thetaTildeFourier_deriv_bound b m hm xi
end Auto
