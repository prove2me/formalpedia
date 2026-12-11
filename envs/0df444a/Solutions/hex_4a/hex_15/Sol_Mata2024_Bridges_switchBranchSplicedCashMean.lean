-- Prove2me | solution 1 for Mata2024.Bridges.switchBranchSplicedCashMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:58.179208+00:00
-- url     : https://prove2.me/submissions/a75e4f70-4ac4-46c9-8c3e-154ad439b8c3

import Theorems.hex_5d.hex_e8.Thm_Mata2024_Bridges_rawSwitchTailCashRepresentation
import Theorems.hex_02.hex_70.Thm_Mata2024_Bridges_lintegralMappedSections
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E C U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (Y : Ω→C×U) (hmY : Measurable Y) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (μ : Measure C) [SFinite μ]
    (hLaw : ((S.Pmap i).restrict {ω | S.state 1 ω = j}).map Y = μ.prod ((S.Pmap j).map Ξ))
    (O : ℝ≥0×U→E) (hmO : Measurable O)
    (hOld : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t, O (t,(Y ω).2) = S.H (S.hold 0 ω+t) ω)
    (hNew : ∀ᵐ ω ∂S.Pmap j, ∀ t,O (t,Ξ ω) = S.H t ω)
    (A : ℝ≥0→Ω→ℝ) (B : ℝ≥0×(C×U)→ℝ) (hmB : Measurable B)
    (hA : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (hB : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      B (t,Y ω) = A (S.hold 0 ω+t) ω-leftLim (fun s : ℝ => A s.toNNReal ω) (S.hold 0 ω:ℝ))
    (𝒜 : C→ℝ≥0→Ω→ℝ)
    (h𝒜 : ∀ c, ∀ᵐ ω ∂S.Pmap j, (∀ t, B (t,c,Ξ ω) = 𝒜 c t ω) ∧
      (Monotone (fun t => 𝒜 c t ω) ∧ 0 ≤ 𝒜 c 0 ω ∧
        ∀ t, ContinuousWithinAt (fun s => 𝒜 c s ω) (Ici t) t))
    (w : C→ℝ≥0∞) (hmW : Measurable w)
    (hW : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j →
      w (Y ω).1 = ENNReal.ofReal (Real.exp (-S.q i*(S.hold 0 ω:ℝ)))) :
    let T : Set Ω := {ω | S.state 1 ω = j}
    Measurable (fun c => switchNPV S j (𝒜 c)) ∧
    (∫⁻ ω in T,(∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω)
      ∂pathMeasure (fun u => A u ω)) ∂S.Pmap i)
      = (∫⁻ ω in T,(∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
        ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun u => A u ω)) ∂S.Pmap i) +
        ∫⁻ c,w c*switchNPV S j (𝒜 c) ∂μ := by
  dsimp only
  let T : Set Ω := {ω | S.state 1 ω = j}
  letI : IsProbabilityMeasure (S.Pmap j) := (hS.2.2.1 j).2.1
  letI : IsProbabilityMeasure ((S.Pmap j).map Ξ) := Measure.isProbabilityMeasure_map hmΞ.aemeasurable
  have hmT : MeasurableSet T := (hS.2.1 {j}).preimage (hS.2.2.2.1 1).1
  obtain ⟨G,hmG,hG,hRead⟩ :=
    Mata2024.Bridges.rawSwitchTailCashRepresentation S hS i j Y Ξ O hmO hOld hNew A B hmB hA hB
  have he (c : C) : (∫⁻ u,G (c,u) ∂((S.Pmap j).map Ξ)) = switchNPV S j (𝒜 c) := by
    have H := hRead c (by
      filter_upwards [h𝒜 c] with ω ho
      have e := funext ho.1
      simpa only [ho.1 0,e] using ho.2)
    rw [Mata2024.Bridges.lintegralMappedSections (S.Pmap j) Ξ hmΞ G hmG c,H]
    apply lintegral_congr_ae
    filter_upwards [h𝒜 c] with ω ho
    rw [funext ho.1]
  have hM : Measurable (fun c => ∫⁻ u,G (c,u) ∂((S.Pmap j).map Ξ)) := hmG.lintegral_prod_right'
  refine ⟨by simpa only [he] using hM,?_⟩
  let F (z : C×U) := w z.1*G z
  have hmF : Measurable F := (hmW.comp measurable_fst).mul hmG
  have hTail : (∫⁻ ω in T,F (Y ω) ∂S.Pmap i) = ∫⁻ c,w c*switchNPV S j (𝒜 c) ∂μ := by
    rw [← lintegral_map hmF hmY,hLaw,lintegral_prod _ hmF.aemeasurable]
    apply lintegral_congr
    intro c
    have hm : Measurable (fun u => G (c,u)) := hmG.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ u,w c*G (c,u) ∂((S.Pmap j).map Ξ)) = _
    rw [lintegral_const_mul _ hm,he]
  let K (ω : Ω) := ∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
    ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun s => A s ω)
  have hAe : ∀ᵐ ω ∂(S.Pmap i).restrict T,
      (∫⁻ t,ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun s => A s ω)) =
        F (Y ω)+K ω := by
    filter_upwards [ae_restrict_of_ae hG,ae_restrict_of_ae hW,ae_restrict_mem hmT] with ω ho hw ht
    simpa only [F,K,hw ht,add_comm] using ho ht
  change (∫⁻ ω,(∫⁻ t,ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun s => A s ω))
    ∂(S.Pmap i).restrict T) = _
  have hmFY : Measurable (fun ω => F (Y ω)) := hmF.comp hmY
  rw [lintegral_congr_ae hAe,lintegral_add_left hmFY,hTail,add_comm]
