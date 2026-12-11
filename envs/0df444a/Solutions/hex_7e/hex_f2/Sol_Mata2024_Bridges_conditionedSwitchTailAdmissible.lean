-- Prove2me | solution 1 for Mata2024.Bridges.conditionedSwitchTailAdmissible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:41.629595+00:00
-- url     : https://prove2.me/submissions/cae26a9e-e0a3-46c4-bb88-11869ff1efe8

import Theorems.hex_f1.hex_0f.Thm_Mata2024_Bridges_finiteConditionedCash
import Theorems.hex_02.hex_70.Thm_Mata2024_Bridges_lintegralMappedSections
import Theorems.hex_61.hex_4d.Thm_Mata2024_Bridges_switchNegativeReservePolicyBound
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E C U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (β : ℝ) (hβ : 1 < β) (i j : E)
    (μ : Measure C) (Y : Ω→C×U) (hmY : Measurable Y) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (hLaw : ((S.Pmap i).restrict {ω | S.state 1 ω = j}).map Y = μ.prod ((S.Pmap j).map Ξ))
    (y : C→ℝ) (ρ : C→Policy Ω)
    (hP : ∀ᵐ c ∂μ, IsPolicy (P:=S.Pmap j) (F:=S.Fmap j) (ρ c) ∧
      ∀ᵐ ω ∂S.Pmap j, ∀ t, 0 ≤ switchReserve S (y c) (ρ c) t ω)
    (w : C→ℝ≥0∞) (hw : Measurable w) (hW : ∀ c, 0 < w c)
    (R : C×U→ℝ≥0∞) (hmR : Measurable R)
    (hEq : ∀ c, IsPolicy (P:=S.Pmap j) (F:=S.Fmap j) (ρ c) →
      (∫⁻ ω,R (c,Ξ ω) ∂S.Pmap j) = switchNPV S j (ρ c).R)
    (hR : (∫⁻ ω in {ω | S.state 1 ω = j},w (Y ω).1*R (Y ω) ∂S.Pmap i) < ⊤) :
    ∀ᵐ c ∂μ, switchAdmissible S j (y c) (ρ c) ∧
      switchNPV S j (ρ c).L < ⊤ ∧ switchValue S β j (ρ c) ≤ (affineExtend β (V S β) (y c) j:EReal) := by
  letI : IsProbabilityMeasure (S.Pmap j) := (hS.1.2.2.1 j).2.1
  letI : IsProbabilityMeasure ((S.Pmap j).map Ξ) :=
    Measure.isProbabilityMeasure_map hmΞ.aemeasurable
  have H := Mata2024.Bridges.finiteConditionedCash (S.Pmap i) {ω | S.state 1 ω = j} μ
    ((S.Pmap j).map Ξ) Y hmY hLaw w hw hW R hmR hR
  filter_upwards [hP,H] with c hP hFin
  have e : (∫⁻ ω,R (c,Ξ ω) ∂S.Pmap j) < ⊤ :=
    (Mata2024.Bridges.lintegralMappedSections (S.Pmap j) Ξ hmΞ R hmR c) ▸ hFin
  have hAd : switchAdmissible S j (y c) (ρ c) := ⟨hP.1,hP.2,(hEq c hP.1) ▸ e⟩
  exact ⟨hAd,Mata2024.Bridges.switchNegativeReservePolicyBound S hS β hβ j (y c) (ρ c) hAd⟩
