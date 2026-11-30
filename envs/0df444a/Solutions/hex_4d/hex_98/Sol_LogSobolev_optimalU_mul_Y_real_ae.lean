-- Prove2me | solution 1 for LogSobolev.optimalU_mul_Y_real_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:00.76791+00:00
-- url     : https://prove2.me/submissions/1d9b4bd6-89d0-4de2-b16c-c9e1afc3c9ad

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
theorem _root_.solution (Y : Ω → ℝ) (hY_nn : 0 ≤ᵐ[μ] Y) (mean : ℝ) :
    ∀ᵐ ω ∂μ, ∃ r : ℝ, (optimalU Y mean ω) * (Y ω : EReal) = r := by
  filter_upwards [hY_nn] with ω hY_nn_ω
  -- Directly prove for this specific ω
  unfold optimalU
  split_ifs with hY
  · use (log (Y ω) - log mean) * Y ω
    rw [← EReal.coe_mul]
  · have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY) hY_nn_ω
    simp only [hY_zero, EReal.coe_zero, mul_zero]
    exact ⟨0, rfl⟩
end LogSobolev
