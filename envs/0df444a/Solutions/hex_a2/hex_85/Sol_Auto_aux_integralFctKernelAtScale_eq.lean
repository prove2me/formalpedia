-- Prove2me | solution 1 for Auto.aux_integralFctKernelAtScale_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:12.38328+00:00
-- url     : https://prove2.me/submissions/fd4338cd-76ec-4e4f-841f-27e910f36d1c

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
universe u
namespace Auto
theorem _root_.solution
    (s : ℝ) (hs : s ≠ 0) (psi : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    aux_integralFctKernelAtScale s psi u =
      ∫ t : ℝ in Set.Icc 1 2,
        aux_bf_realRescaled (s * t) psi (u 0) *
          aux_bf_realRescaled (s * t) psi (u 1) * t⁻¹ := by
  unfold aux_integralFctKernelAtScale rescaled integralFctKernel
  rw [← MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
  simp only [aux_bf_realRescaled]
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp [hs, ht0]
end Auto
