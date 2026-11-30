-- Prove2me | solution 1 for metricEntropy_anti_eps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:54:57.473874+00:00
-- url     : https://prove2.me/submissions/a4862e58-650d-4501-b9f2-ebd4f352b8f6

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_30.hex_35.Thm_metricEntropyOfNat_mono
import Theorems.hex_f7.hex_49.Thm_coveringNumber_anti_eps


set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {eps1 eps2 : ℝ} {s : Set A}
    (heps : eps1 ≤ eps2)
    (hfin1 : coveringNumber eps1 s < ⊤) : metricEntropy eps2 s ≤ metricEntropy eps1 s := by
  unfold metricEntropy
  have hcov := coveringNumber_anti_eps heps (s := s)
  have hfin2 : coveringNumber eps2 s < ⊤ := lt_of_le_of_lt hcov hfin1
  split
  · rename_i h2
    rw [h2] at hfin2
    exact absurd rfl (ne_of_lt hfin2)
  · split
    · rename_i n2 h2 h1
      rw [h1] at hfin1
      exact absurd rfl (ne_of_lt hfin1)
    · rename_i n2 h2 n1 h1
      have hle : n2 ≤ n1 := by
        rw [h1, h2] at hcov
        exact WithTop.coe_le_coe.mp hcov
      exact metricEntropyOfNat_mono hle
