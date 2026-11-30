-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_tilde_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:02.974547+00:00
-- url     : https://prove2.me/submissions/14b111e6-50fe-4cb2-943b-4ef0aa4d9813

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_f0.hex_04.Thm_Auto_aux_thetaPrimitive_tilde_decay_two
public import Theorems.hex_b6.hex_79.Thm_Auto_aux_thetaPrimitive_tilde_continuous

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Integrable (windowBasedBumpFunctions.thetaTilde b) := by
  apply Integrable.mono' (integrable_inv_one_add_sq.const_mul (C_thetaPrimitive 2))
  · exact (aux_thetaPrimitive_tilde_continuous b).aestronglyMeasurable
  · filter_upwards [] with x
    have hdecay := aux_thetaPrimitive_tilde_decay_two b x
    rw [Real.norm_eq_abs]
    calc
      |windowBasedBumpFunctions.thetaTilde b x| ≤
          C_thetaPrimitive 2 * bracketBump x ^ 2 := hdecay
      _ ≤ C_thetaPrimitive 2 * (1 + x ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left ?_ (by norm_num [C_thetaPrimitive, C_uniPair])
        change (1 + |x|)⁻¹ ^ 2 ≤ (1 + x ^ 2)⁻¹
        have hsq : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by
          calc
            1 + x ^ 2 = 1 + |x| ^ 2 := by rw [sq_abs]
            _ ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x]
        have hleft : 0 < 1 + x ^ 2 := by positivity
        have hright : 0 < (1 + |x|) ^ 2 := by positivity
        rw [show (1 + |x|)⁻¹ ^ 2 = ((1 + |x|) ^ 2)⁻¹ by
          rw [← inv_pow]]
        exact (inv_le_inv₀ hright hleft).mpr hsq
end Auto
