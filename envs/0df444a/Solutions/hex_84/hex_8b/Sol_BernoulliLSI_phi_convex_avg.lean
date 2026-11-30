-- Prove2me | solution 1 for BernoulliLSI.phi_convex_avg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:16:06.570129+00:00
-- url     : https://prove2.me/submissions/11f81d02-4281-4ead-ab0c-d8f4dbdfb1bb

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / 2 * log ((a + b) / 2) ≤ (a * log a + b * log b) / 2 := by
  by_cases hab : a + b = 0
  · -- If a + b = 0, then a = b = 0
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · -- Otherwise, use convexity of x log x
    have hconv := Real.convexOn_mul_log
    have ha_mem : a ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ha
    have hb_mem : b ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hb
    have h12 : (0 : ℝ) ≤ 1/2 := by norm_num
    have h12' : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    have hkey := hconv.2 ha_mem hb_mem h12 h12 h12'
    simp only [smul_eq_mul] at hkey
    have hmid_eq : (1/2 : ℝ) * a + (1/2) * b = (a + b) / 2 := by ring
    rw [hmid_eq] at hkey
    calc (a + b) / 2 * log ((a + b) / 2)
        ≤ (1/2) * (a * log a) + (1/2) * (b * log b) := hkey
      _ = (a * log a + b * log b) / 2 := by ring
end BernoulliLSI
