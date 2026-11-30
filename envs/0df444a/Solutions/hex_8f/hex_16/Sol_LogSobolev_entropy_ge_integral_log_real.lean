-- Prove2me | solution 1 for LogSobolev.entropy_ge_integral_log_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:30.795902+00:00
-- url     : https://prove2.me/submissions/f311f74c-2852-4bc3-9fc8-53252bddd1cc

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Theorems.hex_28.hex_b5.Thm_LogSobolev_integralYLogT_of_pos_on_Y
import Theorems.hex_c5.hex_89.Thm_LogSobolev_entropy_ge_integral_log

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ)
    (T : Ω → ℝ) (hT_meas : Measurable T)
    (hT_nn : 0 ≤ᵐ[μ] T)
    (hT_int : Integrable T μ)
    (hT_mean_pos : 0 < ∫ ω, T ω ∂μ)
    (hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω) :
    (∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ) ≤ entropy μ Y := by
  -- When T > 0 on {Y > 0}, integralYLogT equals the Bochner integral
  have h_eq := integralYLogT_of_pos_on_Y Y T hT_pos_on_Y
  have h_le := entropy_ge_integral_log Y hY_meas hY_nn hY_int hY_log_int T hT_meas hT_nn hT_int hT_mean_pos
  rw [h_eq] at h_le
  exact EReal.coe_le_coe_iff.mp h_le
end LogSobolev
