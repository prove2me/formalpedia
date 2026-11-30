-- Prove2me | solution 1 for entropyIntegralTrunc_le_entropyIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:55:59.855322+00:00
-- url     : https://prove2.me/submissions/91b33df1-640c-454c-ab09-0cc46b26c76e

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_34.hex_10.Thm_entropyIntegralENNRealTrunc_le

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution
    {s : Set A} {D : ℝ} (hD : 0 < D) (K : ℕ)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤) :
    entropyIntegralTrunc s (D * 2^(-(K:ℤ))) D ≤ entropyIntegral s D := by
  unfold entropyIntegralTrunc entropyIntegral
  apply ENNReal.toReal_mono hfinite
  exact entropyIntegralENNRealTrunc_le hD K
