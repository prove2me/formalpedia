-- Prove2me | solution 1 for Auto.aux_reduction_hzero_integrand_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:49:29.458641+00:00
-- url     : https://prove2.me/submissions/7ef244c3-f64d-4d51-b8ba-0b7b76336387

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 p : ℝ) :
    aux_reduction_hzero_integrand D q j w0 w1 p =
      (scaledBracketBumpReal (7 / 6 : ℝ) (D.a (j - 1)) (w0 + p) +
        scaledBracketBumpReal (7 / 6 : ℝ) (D.a j) (w0 + p)) *
        aux_reduction_hzero_kernel_factor q j w1 p := by
  by_cases hq : q.orientation = 0 <;>
    simp [aux_reduction_hzero_integrand, aux_reduction_hzero_kernel_factor, hq] <;>
    ring
end Auto
