-- Prove2me | solution 1 for Auto.thetaTOffcenter_scaled_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:45:11.44164+00:00
-- url     : https://prove2.me/submissions/4c96ea16-12a8-40c5-abff-83214b6b5ee7

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    scaledBracketBumpReal 2 1 (-x) = scaledBracketBumpReal 2 1 x := by
  unfold scaledBracketBumpReal
  norm_num only [inv_one, one_mul]
  rw [abs_neg]
end Auto
