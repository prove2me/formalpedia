-- Prove2me | solution 1 for LogSobolev.dualEntropySetT_bddAbove
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:58.946635+00:00
-- url     : https://prove2.me/submissions/71d16a47-bd6d-43fc-b26a-b12b6e4213d2

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Theorems.hex_bc.hex_ef.Thm_LogSobolev_dualEntropySetT_le_entropy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ) (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ) :
    BddAbove (dualEntropySetT μ Y) :=
  ⟨(entropy μ Y : EReal), fun _ hx =>
    dualEntropySetT_le_entropy Y hY_meas hY_nn hY_int hY_log_int _ hx⟩
end LogSobolev
