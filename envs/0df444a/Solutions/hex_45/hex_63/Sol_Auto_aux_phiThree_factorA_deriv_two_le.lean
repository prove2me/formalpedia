-- Prove2me | solution 1 for Auto.aux_phiThree.factorA_deriv_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:06.966388+00:00
-- url     : https://prove2.me/submissions/60c33480-08f6-4450-afbd-b7307eb9417e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_dd.hex_06.Thm_Auto_aux_phiThree_norm_iteratedDeriv_factorA_le
public import Theorems.hex_8c.hex_90.Thm_Auto_aux_phiThree_factorA_scale_two_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (k : ℤ) (hk : (-2 : ℤ) ≤ k) (x : ℝ) :
    ‖iteratedDeriv 2 (factorA k) x‖ ≤ 86 := by
  have hpi : 2 * Real.pi ≤ 8 := by nlinarith [Real.pi_le_four]
  have hpi2 : (2 * Real.pi) ^ (2 : ℕ) ≤ 64 := by
    calc
      (2 * Real.pi) ^ (2 : ℕ) ≤ (8 : ℝ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hpi 2
      _ = 64 := by norm_num
  calc
    ‖iteratedDeriv 2 (factorA k) x‖ ≤
        (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ (2 : ℕ) *
          ((2 * Real.pi) ^ (2 : ℕ) / ((2 : ℕ) + 1 : ℝ)) := by
      simpa only using norm_iteratedDeriv_factorA_le k 2 (by norm_num) x
    _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ (2 : ℕ) *
          ((2 * Real.pi) ^ (2 : ℕ) / 3) := by norm_num
    _ ≤ 4 * ((2 * Real.pi) ^ (2 : ℕ) / 3) := by
      apply mul_le_mul_of_nonneg_right (factorA_scale_two_le k hk)
      positivity
    _ ≤ 4 * (64 / 3) := by
      apply mul_le_mul_of_nonneg_left
      · exact div_le_div_of_nonneg_right hpi2 (by norm_num)
      · norm_num
    _ = 4 * 64 / 3 := by ring
    _ ≤ 86 := by norm_num
end Auto.aux_phiThree
