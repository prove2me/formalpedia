-- Prove2me | solution 1 for dudleyIntegrand_mono_set
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:46.836561+00:00
-- url     : https://prove2.me/submissions/4d340659-fcee-4022-bf4e-28bd4a2525a9

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_c4.hex_45.Thm_metricEntropy_mono_set

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {eps : ℝ} {s₁ s₂ : Set A}
    (hsub : s₁ ⊆ s₂) (hfin : coveringNumber eps s₂ < ⊤) :
    dudleyIntegrand eps s₁ ≤ dudleyIntegrand eps s₂ :=
  ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (metricEntropy_mono_set hsub hfin))
