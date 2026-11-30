-- Prove2me | solution 1 for Auto.aux_caseOne_m1_sqrt_loss_bump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:57.947518+00:00
-- url     : https://prove2.me/submissions/572440e1-9ee5-4aef-b97a-5567dfc1123b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_52.hex_0f.Thm_Auto_aux_caseOne_m1_two_sqrt_eq_threeHalves
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (t p : ℝ) (ht : 0 < t) :
    Real.sqrt (1 + t⁻¹ * |p|) * scaledBracketBump 2 t (-Real.sqrt 2 * p) ≤
      scaledBracketBumpReal (3 / 2 : ℝ) t (Real.sqrt 2 * p) := by
  have hsqrt : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsqrt_one : 1 ≤ Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hbase : 1 + t⁻¹ * |p| ≤ 1 + t⁻¹ * |Real.sqrt 2 * p| := by
    rw [abs_mul, abs_of_nonneg hsqrt]
    gcongr
    simpa using mul_le_mul_of_nonneg_right hsqrt_one (abs_nonneg p)
  have hroot : Real.sqrt (1 + t⁻¹ * |p|) ≤
      Real.sqrt (1 + t⁻¹ * |Real.sqrt 2 * p|) :=
    Real.sqrt_le_sqrt hbase
  have hB : 0 ≤ scaledBracketBump 2 t (-Real.sqrt 2 * p) :=
    aux_scaledBracketBump_nonneg 2 ht _
  have hneg : scaledBracketBump 2 t (-Real.sqrt 2 * p) =
      scaledBracketBump 2 t (Real.sqrt 2 * p) := by
    unfold scaledBracketBump
    rw [show t⁻¹ * (-Real.sqrt 2 * p) = -(t⁻¹ * (Real.sqrt 2 * p)) by ring,
      abs_neg]
  calc
    Real.sqrt (1 + t⁻¹ * |p|) * scaledBracketBump 2 t (-Real.sqrt 2 * p) ≤
        Real.sqrt (1 + t⁻¹ * |Real.sqrt 2 * p|) *
          scaledBracketBump 2 t (-Real.sqrt 2 * p) :=
      mul_le_mul_of_nonneg_right hroot hB
    _ = Real.sqrt (1 + t⁻¹ * |Real.sqrt 2 * p|) *
          scaledBracketBump 2 t (Real.sqrt 2 * p) := by rw [hneg]
    _ = scaledBracketBumpReal (3 / 2 : ℝ) t (Real.sqrt 2 * p) := by
      have hpow : Real.sqrt (1 + t⁻¹ * |Real.sqrt 2 * p|) =
          Real.rpow (1 + t⁻¹ * |Real.sqrt 2 * p|) (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        rfl
      rw [hpow]
      exact aux_caseOne_m1_two_sqrt_eq_threeHalves t (Real.sqrt 2 * p) ht
end Auto
