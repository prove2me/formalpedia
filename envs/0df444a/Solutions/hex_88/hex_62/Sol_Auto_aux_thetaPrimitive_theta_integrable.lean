-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_theta_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:48.144218+00:00
-- url     : https://prove2.me/submissions/3c813d9f-2b47-48c3-96b8-1b985cc96469

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_97.hex_89.Thm_Auto_thetaDecay
public import Theorems.hex_79.hex_4a.Thm_Auto_aux_thetaPrimitive_theta_continuous

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Integrable (windowBasedBumpFunctions.theta b) := by
  apply Integrable.mono' (integrable_inv_one_add_sq.const_mul (C_thetaDecay 3))
  · exact (aux_thetaPrimitive_theta_continuous b).aestronglyMeasurable
  · filter_upwards [] with x
    have hdecay := thetaDecay b 3 (by omega) (by omega) x
    rw [Real.norm_eq_abs]
    calc
      |windowBasedBumpFunctions.theta b x| ≤
          C_thetaDecay 3 * bracketBump x ^ 3 := hdecay
      _ ≤ C_thetaDecay 3 * bracketBump x ^ 2 := by
        apply mul_le_mul_of_nonneg_left ?_ (by norm_num [C_thetaDecay, C_uniPair])
        have hB : 0 ≤ bracketBump x := by rw [bracketBump]; positivity
        have hBle : bracketBump x ≤ 1 := by
          rw [bracketBump]
          rw [show (1 + |x|)⁻¹ = 1 / (1 + |x|) by field_simp]
          exact (div_le_one₀ (by positivity)).2 (by linarith [abs_nonneg x])
        calc
          bracketBump x ^ 3 = bracketBump x ^ 2 * bracketBump x := by ring
          _ ≤ bracketBump x ^ 2 * 1 := by gcongr
          _ = bracketBump x ^ 2 := by ring
      _ ≤ C_thetaDecay 3 * (1 + x ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left ?_ (by norm_num [C_thetaDecay, C_uniPair])
        change (1 + |x|)⁻¹ ^ 2 ≤ (1 + x ^ 2)⁻¹
        have hsq : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by
          calc
            1 + x ^ 2 = 1 + |x| ^ 2 := by rw [sq_abs]
            _ ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x]
        have hleft : 0 < 1 + x ^ 2 := by positivity
        have hright : 0 < (1 + |x|) ^ 2 := by positivity
        rw [show (1 + |x|)⁻¹ ^ 2 = ((1 + |x|) ^ 2)⁻¹ by rw [← inv_pow]]
        exact (inv_le_inv₀ hright hleft).mpr hsq
end Auto
