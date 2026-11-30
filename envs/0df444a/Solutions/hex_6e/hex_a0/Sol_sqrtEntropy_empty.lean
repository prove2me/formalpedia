-- Prove2me | solution 1 for sqrtEntropy_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:49.741509+00:00
-- url     : https://prove2.me/submissions/8827e8de-24bd-4731-8131-12fb3865eedb

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_1a.hex_21.Thm_metricEntropy_empty

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution (eps : ℝ) : sqrtEntropy eps (∅ : Set A) = 0 := by
  simp only [sqrtEntropy, metricEntropy_empty, Real.sqrt_zero]
