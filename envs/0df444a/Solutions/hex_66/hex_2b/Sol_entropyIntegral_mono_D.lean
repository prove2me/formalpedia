-- Prove2me | solution 1 for entropyIntegral_mono_D
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:15.165596+00:00
-- url     : https://prove2.me/submissions/88a67827-1fdd-4b84-81cc-1dfee0d2ba57

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_37.hex_71.Thm_entropyIntegralENNReal_mono_D

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {D₁ D₂ : ℝ}
    (hD : D₁ ≤ D₂)
    (hfinite₂ : entropyIntegralENNReal s D₂ ≠ ⊤) :
    entropyIntegral s D₁ ≤ entropyIntegral s D₂ := by
  unfold entropyIntegral
  have hfinite₁ : entropyIntegralENNReal s D₁ ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite₂ (entropyIntegralENNReal_mono_D hD)
  rw [ENNReal.toReal_le_toReal hfinite₁ hfinite₂]
  exact entropyIntegralENNReal_mono_D hD
