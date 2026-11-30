-- Prove2me | solution 1 for Auto.aux_caseOne_m1_sqrt_arg_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:02:34.752559+00:00
-- url     : https://prove2.me/submissions/b7cb4355-a7f3-4b65-91f2-4f00b3065b46

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (N t p : ℝ)
    (hN : 0 ≤ N) (ht : 0 < t) :
    scaledBracketBumpReal N t (Real.sqrt 2 * p) ≤
      scaledBracketBumpReal N t p := by
  have hsqrt0 : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsqrt1 : 1 ≤ Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hbase : 1 + |t⁻¹ * p| ≤ 1 + |t⁻¹ * (Real.sqrt 2 * p)| := by
    rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos ht,
      abs_of_nonneg hsqrt0]
    gcongr
    simpa using mul_le_mul_of_nonneg_right hsqrt1 (abs_nonneg p)
  unfold scaledBracketBumpReal
  apply mul_le_mul_of_nonneg_left
  · exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
  · exact inv_nonneg.mpr ht.le
end Auto
