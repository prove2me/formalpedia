-- Prove2me | solution 1 for LogSobolev.sSup_le_of_forall_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:25.106566+00:00
-- url     : https://prove2.me/submissions/ec35c248-ef0f-414d-aa1c-a5c2a21e4972

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution {S : Set EReal} {b : ℝ} (hb : ∀ x ∈ S, x ≤ (b : EReal)) :
    sSup S ≤ (b : EReal) := by
  apply csSup_le'
  intro x hx
  exact hb x hx
end LogSobolev
