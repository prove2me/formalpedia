-- Prove2me | solution 1 for Auto.thetaTOffcenter_sq_eq_scaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:25:25.113054+00:00
-- url     : https://prove2.me/submissions/0ec1c99b-bad7-4137-b1dc-05044ce36c22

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
    bracketBump x ^ 2 = scaledBracketBumpReal 2 1 x := by
  unfold bracketBump scaledBracketBumpReal
  norm_num only [inv_one, one_mul]
  calc
    (1 + |x|)⁻¹ ^ 2 = ((1 + |x|) ^ 2)⁻¹ := inv_pow _ _
    _ = (Real.rpow (1 + |x|) (2 : ℝ))⁻¹ :=
      congrArg Inv.inv (Real.rpow_natCast (1 + |x|) 2).symm
    _ = Real.rpow (1 + |x|) (-(2 : ℝ)) :=
      (Real.rpow_neg (by positivity) _).symm
end Auto
