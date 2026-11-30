-- Prove2me | solution 1 for LogSobolev.entropy_duality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:06.176871+00:00
-- url     : https://prove2.me/submissions/b601126f-2e7f-4eab-901b-73be20365859

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Theorems.hex_42.hex_f0.Thm_LogSobolev_optimalU_in_dualEntropySet
import Theorems.hex_ca.hex_20.Thm_LogSobolev_entropy_eq_zero_of_mean_zero
import Theorems.hex_c2.hex_c8.Thm_LogSobolev_zero_in_dualEntropySet_of_mean_zero
import Theorems.hex_68.hex_6b.Thm_LogSobolev_dualEntropySet_le_entropy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ) :
    entropy μ Y = sSup (dualEntropySet μ Y) := by
  -- Case split on whether E[Y] = 0 or E[Y] > 0
  by_cases hY_mean : ∫ ω, Y ω ∂μ = 0
  · -- Case E[Y] = 0: both sides equal 0
    have h_ent_zero := entropy_eq_zero_of_mean_zero Y hY_nn hY_int hY_mean
    have h_zero_mem := zero_in_dualEntropySet_of_mean_zero (μ := μ) Y
    rw [h_ent_zero]
    apply le_antisymm
    · -- 0 ≤ sSup: 0 is in the set
      apply le_csSup _ h_zero_mem
      use 0
      intro x hx
      have := dualEntropySet_le_entropy Y hY_meas hY_nn hY_int hY_log_int x hx
      rw [h_ent_zero] at this
      exact this
    · -- sSup ≤ 0: all elements ≤ 0 (which is entropy)
      apply csSup_le ⟨0, h_zero_mem⟩
      intro x hx
      have := dualEntropySet_le_entropy Y hY_meas hY_nn hY_int hY_log_int x hx
      rw [h_ent_zero] at this
      exact this
  · -- Case E[Y] > 0
    have hY_mean_pos : 0 < ∫ ω, Y ω ∂μ := by
      apply (integral_nonneg_of_ae hY_nn).lt_of_ne'
      exact hY_mean
    apply le_antisymm
    · -- entropy ≤ sSup: entropy is in the set, and set is bounded above
      have h_mem := optimalU_in_dualEntropySet Y hY_meas hY_nn hY_int hY_mean_pos hY_log_int
      apply le_csSup _ h_mem
      -- Show the set is bounded above by entropy
      use entropy μ Y
      intro x hx
      exact dualEntropySet_le_entropy Y hY_meas hY_nn hY_int hY_log_int x hx
    · -- sSup ≤ entropy: all elements ≤ entropy
      apply csSup_le
      · -- Set is nonempty (entropy is in it)
        exact ⟨entropy μ Y, optimalU_in_dualEntropySet Y hY_meas hY_nn hY_int hY_mean_pos hY_log_int⟩
      · -- All elements ≤ entropy
        intro x hx
        exact dualEntropySet_le_entropy Y hY_meas hY_nn hY_int hY_log_int x hx
end LogSobolev
