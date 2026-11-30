-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_normalizer_dominates_thetaTilde_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:57.334848+00:00
-- url     : https://prove2.me/submissions/3a880d5f-4fee-4012-8f93-b5209182c60a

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
    8 * ((2 : ℝ) ^ 14 * C_uniPair) ^ 2 ≤
      aux_leftBumpOneShort_whitneyNormalizer := by
  norm_num [aux_leftBumpOneShort_whitneyNormalizer, C_thetaPrimitive,
    C_uniPair, C_thetaTOffcenter]
end Auto
