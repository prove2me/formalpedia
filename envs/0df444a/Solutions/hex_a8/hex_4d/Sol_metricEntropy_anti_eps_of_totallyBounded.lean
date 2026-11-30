-- Prove2me | solution 1 for metricEntropy_anti_eps_of_totallyBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:35.156269+00:00
-- url     : https://prove2.me/submissions/5d8dfc48-c038-446b-a4d4-f24dc4046605

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_91.hex_74.Thm_metricEntropy_anti_eps

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {eps1 eps2 : ℝ} {s : Set A}
    (heps1 : 0 < eps1) (heps : eps1 ≤ eps2)
    (hs : TotallyBounded s) : metricEntropy eps2 s ≤ metricEntropy eps1 s :=
  metricEntropy_anti_eps heps (coveringNumber_lt_top_of_totallyBounded heps1 hs)
