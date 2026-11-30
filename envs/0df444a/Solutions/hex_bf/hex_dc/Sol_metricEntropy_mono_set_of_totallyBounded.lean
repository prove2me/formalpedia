-- Prove2me | solution 1 for metricEntropy_mono_set_of_totallyBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:44.934545+00:00
-- url     : https://prove2.me/submissions/08af042a-5ff3-42e7-9d19-62fb50d8dc42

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
theorem _root_.solution {eps : ℝ} {s t : Set A}
    (heps : 0 < eps) (h : s ⊆ t) (ht : TotallyBounded t) :
    metricEntropy eps s ≤ metricEntropy eps t :=
  metricEntropy_mono_set h (coveringNumber_lt_top_of_totallyBounded heps ht)
