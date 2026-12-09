-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.poissonPolicyEquivalence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:54:15.809042+00:00
-- url     : https://prove2.me/submissions/2ffb534b-85f6-4c72-b21f-3a08aef97d5a

import Theorems.hex_61.hex_39.Thm_Renaud2019_Parisian_occupation_discount
import Theorems.hex_7a.hex_82.Thm_Renaud2019_Parisian_Bridges_poissonNegativeSectionSurvival
import Theorems.hex_65.hex_fb.Thm_Renaud2019_Parisian_Bridges_survivalTonelli
import Theorems.hex_25.hex_59.Thm_Renaud2019_Parisian_Bridges_poissonRuinMeasurable
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    ∀ {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
      (T : ℕ → Ξ → ℝ≥0), IsPoissonClock Q p T →
      ∀ x : ℝ, ∀ D : ℝ≥0 → Ω → ℝ, IsParisianPolicy L x D →
      (∀ (ω : Ω) (s : ℝ≥0),
        Q {η | (s : ℝ≥0∞) < poissonRuin (riskProcess L x D) T ω η} =
          ENNReal.ofReal (Real.exp (-p*(negativeOccupation (riskProcess L x D) s ω).toReal))) ∧
      poissonPolicyValue Q T L q x D = clockPolicyValue L p q x D := by
  intro Ξ mΞ Q T hT x D hD
  letI : IsProbabilityMeasure Q := hT.1
  let U := riskProcess L x D
  have hU : Measurable (Function.uncurry U) :=
    (measurable_const.add (chat04_levy_joint_time_state_measurable L)).sub hD.2.1
  have hpath (ω : Ω) : Measurable (fun t => U t ω) := hU.comp (measurable_id.prodMk measurable_const)
  have he (ω : Ω) (s : ℝ≥0) :
      Q {η | (s : ℝ≥0∞) < poissonRuin U T ω η} =
        ENNReal.ofReal (Real.exp (-p*(negativeOccupation U s ω).toReal)) :=
    Bridges.poissonNegativeSectionSurvival Q p T hT U ω (hpath ω) s
  refine ⟨he, ?_⟩
  rw [(occupation_discount L hL p q hp hq).2 x D hD]
  unfold poissonPolicyValue occupationPolicyValue
  apply lintegral_congr
  intro ω
  letI : SFinite (dividendMeasure D ω) := by
    unfold dividendMeasure
    split <;> infer_instance
  exact Bridges.survivalTonelli U ω Q (dividendMeasure D ω) p q
    (poissonRuin U T ω) (Bridges.poissonRuinMeasurable T hT.2.1 U ω (hpath ω)) (he ω)
