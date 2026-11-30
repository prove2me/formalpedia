-- Prove2me | solution 1 for LogSobolev.dualEntropySet_le_entropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:43.768421+00:00
-- url     : https://prove2.me/submissions/d8f1381c-7ef4-4508-9362-0caac06a60cc

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Theorems.hex_ca.hex_20.Thm_LogSobolev_entropy_eq_zero_of_mean_zero
import Theorems.hex_29.hex_55.Thm_LogSobolev_entropy_nonneg_sub_integral_of_exp_constraint

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (_hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ)
    (x : ℝ) (hx : x ∈ dualEntropySet μ Y) :
    x ≤ entropy μ Y := by
  obtain ⟨_U, _hU_meas, _hU_exp_int, u, _hu_meas, _hU_eq_u, _hUY_int, hx_eq⟩ := hx
  rw [hx_eq]

  -- The bound follows from the entropy duality identity.
  -- The key steps are:
  -- 1. E[e^U] = 1 where U = u on {Y > 0}
  -- 2. Ent(Y) - E[uY] = Ent_ν[g] ≥ 0 (entropy under tilted measure)

  have h_key : entropy μ Y - ∫ ω, u ω * Y ω ∂μ ≥ 0 := by
    by_cases hY_zero : ∫ ω, Y ω ∂μ = 0
    · -- If E[Y] = 0, then Y = 0 a.e., so both entropy and ∫ uY are 0
      have hY_ae_zero : Y =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hY_nn hY_int).mp hY_zero
      have h_ent_zero : entropy μ Y = 0 := entropy_eq_zero_of_mean_zero Y hY_nn hY_int hY_zero
      have h_uY_zero : ∫ ω, u ω * Y ω ∂μ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hY_ae_zero] with ω hω
        simp [hω]
      simp [h_ent_zero, h_uY_zero]
    · -- If E[Y] > 0, use the variational bound
      exact entropy_nonneg_sub_integral_of_exp_constraint hY_nn hY_int hY_log_int
        _hU_meas _hU_exp_int _hu_meas _hU_eq_u _hUY_int

  linarith
end LogSobolev
