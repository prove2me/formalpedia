-- Prove2me | solution 1 for Auto.aux_uniPair_halfPi_abs_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:53.824996+00:00
-- url     : https://prove2.me/submissions/813229ea-c080-4a42-86f2-0355a561fea6

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : |Real.pi / 2| ≤ (2 : ℝ) := by
  rw [abs_of_nonneg (by positivity)]
  nlinarith [Real.pi_le_four]
end Auto
