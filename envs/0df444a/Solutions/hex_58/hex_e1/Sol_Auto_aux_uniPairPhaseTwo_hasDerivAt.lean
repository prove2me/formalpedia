-- Prove2me | solution 1 for Auto.aux_uniPairPhaseTwo_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:07.492444+00:00
-- url     : https://prove2.me/submissions/fb029a5d-a686-4599-bc54-ed3e4ca71ad2

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_b5.hex_7f.Thm_Auto_aux_uniPairProfile_iteratedDeriv_hasDerivAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    HasDerivAt aux_uniPairPhaseTwo (aux_uniPairPhaseThree x) x := by
  have hprofile : HasDerivAt (iteratedDeriv 2 aux_uniPairProfile)
      (iteratedDeriv 3 aux_uniPairProfile x) x := by
    simpa only [show (2 + 1 : ℕ) = 3 by norm_num] using
      aux_uniPairProfile_iteratedDeriv_hasDerivAt 2 x
  change HasDerivAt
    (fun y : ℝ => -(Real.pi / 2) * iteratedDeriv 2 aux_uniPairProfile y)
    (-(Real.pi / 2) * iteratedDeriv 3 aux_uniPairProfile x) x
  exact hprofile.const_mul (-(Real.pi / 2))
end Auto
