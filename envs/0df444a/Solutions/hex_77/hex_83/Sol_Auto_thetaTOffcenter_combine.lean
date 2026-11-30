-- Prove2me | solution 1 for Auto.thetaTOffcenter_combine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:58:38.516008+00:00
-- url     : https://prove2.me/submissions/80368706-ee8c-46a5-9000-99e175152e3f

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
theorem _root_.solution (R : ℝ) (hR : 0 < R) :
    Real.rpow R (-(1 / 2 : ℝ)) * R⁻¹ = Real.rpow R (-(3 / 2 : ℝ)) := by
  calc
    Real.rpow R (-(1 / 2 : ℝ)) * R⁻¹ =
        Real.rpow R (-(1 / 2 : ℝ)) * Real.rpow R (-1 : ℝ) := by
          rw [show R⁻¹ = Real.rpow R (-1 : ℝ) from (Real.rpow_neg_one R).symm]
    _ = Real.rpow R (-(1 / 2 : ℝ) + (-1 : ℝ)) :=
      (Real.rpow_add hR _ _).symm
    _ = Real.rpow R (-(3 / 2 : ℝ)) := by congr 1; ring
end Auto
