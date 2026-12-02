-- Prove2me | solution 1 for KallMayerSLP.CondExp.eq_4_33
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:26:55.451082+00:00
-- url     : https://prove2.me/submissions/eb27fa39-2db0-47f2-9a96-b164a6c59b16

import Mathlib
import Definitions.hex_ed.hex_32.Def_MultistageStochastic_RiskFunctional
import Definitions.hex_22.hex_a0.Def_KallMayerSLP_CondExp_IsQuantile
import Definitions.hex_0b.hex_25.Def_KallMayerSLP_CondExp_cvarObjective
import Definitions.hex_c4.hex_88.Def_KallMayerSLP_CondExp_cvar
import Definitions.hex_aa.hex_cb.Def_KallMayerSLP_CondExp_condTailMean
import Theorems.hex_e8.hex_ee.Thm_KallMayerSLP_CondExp_quantile_set_eq_Icc
import Theorems.hex_a8.hex_53.Thm_KallMayerSLP_CondExp_nu_le_cvar
import Theorems.hex_55.hex_27.Thm_KallMayerSLP_CondExp_eq_4_28

set_option autoImplicit false
open MeasureTheory KallMayerSLP.CondExp

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ϑ : Ω → ℝ) (hϑ : Measurable ϑ) (hint : Integrable ϑ μ)
    (hF : Continuous fun z : ℝ => μ.real {ω | ϑ ω ≤ z}) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    cvar μ ϑ α = condTailMean μ ϑ (MultistageStochastic.valueAtRisk μ ϑ α) := by
  have hq := quantile_set_eq_Icc μ ϑ hϑ α hα0 hα1
  have hν : IsQuantile μ ϑ α (MultistageStochastic.valueAtRisk μ ϑ α) := by
    have hm : MultistageStochastic.valueAtRisk μ ϑ α ∈ {z : ℝ | IsQuantile μ ϑ α z} := by
      rw [hq.2.2]
      exact ⟨le_rfl, hq.2.1⟩
    exact hm
  have hmean := (eq_4_28 μ ϑ hϑ hint hF α hα0 hα1
    (MultistageStochastic.valueAtRisk μ ϑ α) hν).2.2
  rw [(nu_le_cvar μ ϑ hϑ hint α hα0 hα1).2.1]
  simpa only [cvarObjective] using hmean.symm
