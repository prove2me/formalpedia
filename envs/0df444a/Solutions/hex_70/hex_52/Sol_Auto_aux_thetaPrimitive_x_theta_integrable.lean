-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_x_theta_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:55.040127+00:00
-- url     : https://prove2.me/submissions/5dde928b-dc2d-4a90-a132-478dd8e277d8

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
    Integrable (fun x : ℝ => x * windowBasedBumpFunctions.theta b x) := by
  apply Integrable.mono' (integrable_inv_one_add_sq.const_mul (C_thetaDecay 3))
  · exact (continuous_id.mul
      (aux_thetaPrimitive_theta_continuous b)).aestronglyMeasurable
  · filter_upwards [] with x
    have hdecay := thetaDecay b 3 (by omega) (by omega) x
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |x| * |windowBasedBumpFunctions.theta b x| ≤
          |x| * (C_thetaDecay 3 * bracketBump x ^ 3) := by gcongr
      _ = C_thetaDecay 3 * (|x| * bracketBump x) * bracketBump x ^ 2 := by ring
      _ ≤ C_thetaDecay 3 * bracketBump x ^ 2 := by
        have hxB : |x| * bracketBump x ≤ 1 := by
          rw [bracketBump,
            show |x| * (1 + |x|)⁻¹ = |x| / (1 + |x|) by field_simp]
          exact (div_le_one₀ (by positivity)).2 (by linarith [abs_nonneg x])
        have hC : 0 ≤ C_thetaDecay 3 := by norm_num [C_thetaDecay, C_uniPair]
        have hB2 : 0 ≤ bracketBump x ^ 2 := by
          exact pow_nonneg (by rw [bracketBump]; positivity) _
        nlinarith [mul_nonneg hC hB2]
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
