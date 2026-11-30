-- Prove2me | solution 1 for LogSobolev.dualEntropySetT_le_entropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:20.88603+00:00
-- url     : https://prove2.me/submissions/3a7d628e-fa91-4a3c-9e7b-9812f22f537e

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_28.hex_b5.Thm_LogSobolev_integralYLogT_of_pos_on_Y
import Theorems.hex_56.hex_6b.Thm_LogSobolev_integralYLogT_eq_bot
import Theorems.hex_cb.hex_f6.Thm_LogSobolev_T_value_in_dualEntropySet
import Theorems.hex_68.hex_6b.Thm_LogSobolev_dualEntropySet_le_entropy
import Theorems.hex_07.hex_a1.Thm_LogSobolev_entropy_nonneg

attribute [local simp] LogSobolev.logExtendedReal_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ) (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ)
    (x : EReal) (hx : x ∈ dualEntropySetT μ Y) :
    x ≤ (entropy μ Y : EReal) := by
  obtain ⟨T, hT_meas, hT_nn, hT_int, hT_mean_pos, hx_eq⟩ := hx
  by_cases hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω
  · -- T > 0 on {Y > 0}, so the value is a real integral
    rw [integralYLogT_of_pos_on_Y Y T hT_pos_on_Y] at hx_eq
    rw [hx_eq]
    -- Case split on integrability of the integrand
    let f := fun ω => Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ))
    by_cases hf_int : Integrable f μ
    · -- If integrable, use correspondence with dualEntropySet
      have h_in_set := T_value_in_dualEntropySet Y hY_nn T hT_meas hT_nn
        hT_int hT_mean_pos hT_pos_on_Y hf_int
      have h_le := dualEntropySet_le_entropy Y hY_meas hY_nn hY_int hY_log_int
        (∫ ω, f ω ∂μ) h_in_set
      exact EReal.coe_le_coe_iff.mpr h_le
    · -- If not integrable, Mathlib integral returns 0
      have h_int_zero : ∫ ω, f ω ∂μ = 0 := integral_undef hf_int
      rw [h_int_zero]
      simp only [EReal.coe_zero]
      -- 0 ≤ entropy by entropy_nonneg
      exact EReal.coe_nonneg.mpr (entropy_nonneg hY_nn hY_int hY_log_int)
  · -- T = 0 on some {Y > 0}, so value is ⊥
    rw [integralYLogT_eq_bot Y T hT_pos_on_Y] at hx_eq
    rw [hx_eq]
    exact bot_le
end LogSobolev
