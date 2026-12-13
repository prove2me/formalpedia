-- Prove2me | solution 1 for KLP2012.Bridges.controlledRiskProcessCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:50:20.334723+00:00
-- url     : https://prove2.me/submissions/959fefa2-8032-46c8-8d15-c62544e2c3f5

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_c6.hex_c9.Thm_KLP2012_Bridges_cumulativeRateRegularity
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ : ℝ) (l : ℝ≥0 → Ω → ℝ) (hl : KLP2012.AdmissibleRate X x δ l) :
    let U := KLP2012.riskProcess X x l
    Adapted 𝓕 U ∧ Measurable (Function.uncurry U) ∧
    (∀ ω t,ContinuousWithinAt (U · ω) (Ici t) t) ∧
    (∀ ω t,0 < t → ∃ v,Tendsto (U · ω) (𝓝[<] t) (𝓝 v)) := by
  intro U
  have hL := KLP2012.Bridges.cumulativeRateRegularity X x δ l hl
  have hC (ω : Ω) : Continuous (fun t=>KLP2012.cumulative l t ω) := (hL ω).2.continuous
  have hU : Adapted 𝓕 U := by
    intro t
    change Measurable[𝓕 t] (fun ω=>x+X.X t ω-KLP2012.cumulative l t ω)
    exact (measurable_const.add (X.adapted t)).sub (hl.2.2 t)
  have hR (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (U · ω) (Ici t) t :=
    (continuousWithinAt_const.add (X.rightCont ω t)).sub ((hC ω).continuousAt.continuousWithinAt)
  refine ⟨hU,rightContinuous_measurable_sections_joint_evaluation U
    (fun t=>(hU t).mono (𝓕.le t) le_rfl) hR,hR,?_⟩
  intro ω t ht
  obtain ⟨a,ha⟩ := X.leftLim ω t ht
  exact ⟨x+a-KLP2012.cumulative l t ω,
    (tendsto_const_nhds.add ha).sub ((hC ω).continuousAt.continuousWithinAt)⟩
