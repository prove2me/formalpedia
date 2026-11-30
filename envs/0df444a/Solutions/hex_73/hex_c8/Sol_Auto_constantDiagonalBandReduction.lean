-- Prove2me | solution 1 for Auto.constantDiagonalBandReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:02:20.063531+00:00
-- url     : https://prove2.me/submissions/7f7c9156-d251-4139-8cd0-5c5dceb59fb8

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_a4.hex_57.Thm_Auto_CnReduction_nonneg
public import Theorems.hex_08.hex_ae.Thm_Auto_constantIncreaseDataReduction
public import Theorems.hex_fc.hex_10.Thm_Auto_constantNReduction


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
set_option exponentiation.threshold 600
namespace Auto
theorem _root_.solution :
    C_diagonalBandReduction < (63 / 64 : ℝ) * (2 : ℝ) ^ 480 := by
  have hn0 : 0 ≤ C_nReduction := CnReduction_nonneg
  have hn := constantNReduction
  have hi := constantIncreaseDataReduction
  have hn' : C_nReduction < (2 : ℝ) ^ 75 := by
    exact hn.trans (by norm_num)
  have hi' : C_increaseDataReduction < (2 : ℝ) ^ 477 := by
    exact hi.trans (by norm_num)
  have hprod : C_nReduction * C_increaseDataReduction < (2 : ℝ) ^ 552 := by
    calc
      C_nReduction * C_increaseDataReduction ≤ C_nReduction * (2 : ℝ) ^ 477 :=
        mul_le_mul_of_nonneg_left (le_of_lt hi') hn0
      _ < (2 : ℝ) ^ 75 * (2 : ℝ) ^ 477 :=
        mul_lt_mul_of_pos_right hn' (by positivity)
      _ = (2 : ℝ) ^ 552 := by rw [← pow_add]
  have hsqrt : Real.sqrt (C_nReduction * C_increaseDataReduction) < (2 : ℝ) ^ 276 := by
    apply (Real.sqrt_lt' (by positivity)).2
    calc
      C_nReduction * C_increaseDataReduction < (2 : ℝ) ^ 552 := hprod
      _ = ((2 : ℝ) ^ 276) ^ 2 := by rw [← pow_mul]
  have hfirst : (2 : ℝ) ^ 4 * Real.sqrt (C_nReduction * C_increaseDataReduction) <
      (2 : ℝ) ^ 280 := by
    calc
      (2 : ℝ) ^ 4 * Real.sqrt (C_nReduction * C_increaseDataReduction) <
          (2 : ℝ) ^ 4 * (2 : ℝ) ^ 276 := by gcongr
      _ = (2 : ℝ) ^ 280 := by rw [← pow_add]
  have hdiv280 : (2 : ℝ) ^ 480 / 64 = (2 : ℝ) ^ 474 := by
    apply (div_eq_iff (by norm_num : (64 : ℝ) ≠ 0)).mpr
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add]
  have hfirst' : (2 : ℝ) ^ 4 * Real.sqrt (C_nReduction * C_increaseDataReduction) <
      (1 / 64 : ℝ) * (2 : ℝ) ^ 480 := by
    calc
      (2 : ℝ) ^ 4 * Real.sqrt (C_nReduction * C_increaseDataReduction) <
          (2 : ℝ) ^ 280 := hfirst
      _ < (2 : ℝ) ^ 474 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
      _ = (1 / 64 : ℝ) * (2 : ℝ) ^ 480 := by
        rw [show (1 / 64 : ℝ) * (2 : ℝ) ^ 480 = (2 : ℝ) ^ 480 / 64 by ring, hdiv280]
  have hdiv477 : (2 : ℝ) ^ 480 / 8 = (2 : ℝ) ^ 477 := by
    apply (div_eq_iff (by norm_num : (8 : ℝ) ≠ 0)).mpr
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]
  have hsecond : (2 : ℝ) ^ 3 * C_increaseDataReduction <
      (31 / 32 : ℝ) * (2 : ℝ) ^ 480 := by
    calc
      (2 : ℝ) ^ 3 * C_increaseDataReduction <
          (2 : ℝ) ^ 3 * ((31 / 32 : ℝ) * (2 : ℝ) ^ 477) := by gcongr
      _ = (31 / 32 : ℝ) * (2 : ℝ) ^ 480 := by
        rw [show (2 : ℝ) ^ 477 = (2 : ℝ) ^ 480 / 8 by rw [hdiv477]]
        ring
  unfold C_diagonalBandReduction
  calc
    (2 : ℝ) ^ 4 * Real.sqrt (C_nReduction * C_increaseDataReduction) +
        (2 : ℝ) ^ 3 * C_increaseDataReduction <
        (1 / 64 : ℝ) * (2 : ℝ) ^ 480 + (31 / 32 : ℝ) * (2 : ℝ) ^ 480 :=
      add_lt_add hfirst' hsecond
    _ = (63 / 64 : ℝ) * (2 : ℝ) ^ 480 := by ring
end Auto
