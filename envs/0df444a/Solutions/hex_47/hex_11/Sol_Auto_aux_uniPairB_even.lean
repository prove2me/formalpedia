-- Prove2me | solution 1 for Auto.aux_uniPairB_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:45:09.074294+00:00
-- url     : https://prove2.me/submissions/9806039d-10c3-4576-b777-60ea3fa42423

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_9a.hex_fc.Thm_Auto_aux_uniPairProfile_even

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) : aux_uniPairB (-x) = aux_uniPairB x := by
  unfold aux_uniPairB aux_uniPairBReal aux_uniPairPhase
  rw [aux_uniPairProfile_even]
end Auto
