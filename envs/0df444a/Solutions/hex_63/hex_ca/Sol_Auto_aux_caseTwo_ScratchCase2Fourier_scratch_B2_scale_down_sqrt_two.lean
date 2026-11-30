-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.scratch_B2_scale_down_sqrt_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:46.297078+00:00
-- url     : https://prove2.me/submissions/efddcba6-b5a6-4896-8986-e7c8ae8109bd

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_17.hex_d7.Thm_Auto_aux_scaledBracketBump_scale_le


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (t x : ℝ) (ht : 0 < t) :
    scaledBracketBump 2 (t / Real.sqrt 2) x ≤
      Real.sqrt 2 * scaledBracketBump 2 t x := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_one : 1 ≤ Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  apply aux_scaledBracketBump_scale_le 2 (s := t / Real.sqrt 2)
    (t := t) (A := Real.sqrt 2)
  · exact div_pos ht hsqrt
  · exact ht
  · apply (div_le_iff₀ hsqrt).2
    nlinarith
  · exact hsqrt.le
  · apply le_of_eq
    field_simp [hsqrt.ne']
end Auto.aux_caseTwo.ScratchCase2Fourier
