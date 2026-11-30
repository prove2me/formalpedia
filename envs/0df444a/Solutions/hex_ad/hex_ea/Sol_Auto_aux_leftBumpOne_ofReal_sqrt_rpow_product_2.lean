-- Prove2me | solution 2 for Auto.aux_leftBumpOne_ofReal_sqrt_rpow_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:48:36.702443+00:00
-- url     : https://prove2.me/submissions/d48b6ca6-2e67-4a16-8e12-77e049455011

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (k : ℤ) :
    ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)) *
        ENNReal.ofReal C ^ ((2 : ℝ)⁻¹) * ENNReal.ofReal D ^ ((2 : ℝ)⁻¹) =
      ENNReal.ofReal
        (Real.sqrt C * Real.sqrt D * Real.rpow 2 ((k : ℝ) / 2)) := by
  have hhalf : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  rw [ENNReal.ofReal_rpow_of_nonneg hC hhalf,
    ENNReal.ofReal_rpow_of_nonneg hD hhalf]
  have hCsqrt : C ^ ((2 : ℝ)⁻¹) = Real.sqrt C := by
    convert (Real.sqrt_eq_rpow C).symm using 1; norm_num
  have hDsqrt : D ^ ((2 : ℝ)⁻¹) = Real.sqrt D := by
    convert (Real.sqrt_eq_rpow D).symm using 1; norm_num
  rw [hCsqrt, hDsqrt]
  have hsC : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  have hsD : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
  have hkpow : 0 ≤ Real.rpow 2 ((k : ℝ) / 2) :=
    Real.rpow_nonneg (by norm_num) _
  calc
    ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)) * ENNReal.ofReal (Real.sqrt C) *
        ENNReal.ofReal (Real.sqrt D) =
        ENNReal.ofReal
          (Real.rpow 2 ((k : ℝ) / 2) * Real.sqrt C * Real.sqrt D) := by
          rw [← ENNReal.ofReal_mul hkpow,
            ← ENNReal.ofReal_mul (mul_nonneg hkpow hsC)]
    _ = ENNReal.ofReal
          (Real.sqrt C * Real.sqrt D * Real.rpow 2 ((k : ℝ) / 2)) := by
          congr 1
          ring
end Auto
