-- Prove2me | solution 1 for LogSobolev.integral_optimalU_mul_Y_eq_entropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:29:20.731098+00:00
-- url     : https://prove2.me/submissions/410d90af-a0ff-4bb9-8b99-5faf071d9e1a

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ) :
    ∫ ω, optimalU_mul_Y_toReal Y (∫ ω', Y ω' ∂μ) ω ∂μ = entropy μ Y := by
  unfold entropy optimalU_mul_Y_toReal
  -- We need to show:
  -- ∫ (if 0 < Y then (log Y - log E[Y]) * Y else 0) = ∫ Y log Y - E[Y] * log E[Y]
  have h_eq : ∀ᵐ ω ∂μ, (if 0 < Y ω then (log (Y ω) - log (∫ ω', Y ω' ∂μ)) * Y ω else 0) =
      Y ω * log (Y ω) - log (∫ ω', Y ω' ∂μ) * Y ω := by
    filter_upwards [hY_nn] with ω hY_nn_ω
    split_ifs with hY_pos
    · ring
    · -- Y ω = 0 (since Y ω ≥ 0 and not Y ω > 0)
      have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
      simp [hY_zero]
  rw [integral_congr_ae h_eq]
  have h_const_int : Integrable (fun ω => log (∫ ω', Y ω' ∂μ) * Y ω) μ :=
    hY_int.const_mul _
  rw [integral_sub hY_log_int h_const_int]
  -- ∫ log(E[Y]) * Y = log(E[Y]) * ∫ Y
  have h_const : ∫ ω, log (∫ ω', Y ω' ∂μ) * Y ω ∂μ = log (∫ ω', Y ω' ∂μ) * ∫ ω, Y ω ∂μ := by
    rw [← integral_const_mul]
  rw [h_const]
  ring
end LogSobolev
