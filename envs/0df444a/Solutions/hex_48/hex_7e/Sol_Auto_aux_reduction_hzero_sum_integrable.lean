-- Prove2me | solution 1 for Auto.aux_reduction_hzero_sum_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:49:57.33255+00:00
-- url     : https://prove2.me/submissions/22022dbf-7d60-4b0f-bea5-4edc62872c7a

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_68.hex_3d.Thm_Auto_aux_reduction_integrable_finset_sum
public import Theorems.hex_90.hex_06.Thm_Auto_aux_reduction_hzero_integrand_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData)
    (j : ℤ) (w0 w1 : ℝ) :
    Integrable (fun p : ℝ => ∑ q ∈ D.triples,
      aux_reduction_hzero_integrand D q j w0 w1 p) := by
  exact aux_reduction_integrable_finset_sum D.triples
    (fun q p => aux_reduction_hzero_integrand D q j w0 w1 p)
    (fun q _ => aux_reduction_hzero_integrand_integrable D q j w0 w1)
end Auto
