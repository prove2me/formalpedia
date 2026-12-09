-- Prove2me | solution 1 for Noba2021.Bridges.candidateBarrierOccupationIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:40:28.608978+00:00
-- url     : https://prove2.me/submissions/89e1e77a-01ac-4b60-9cb1-f00aa338e801

import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_cd.hex_84.Thm_Noba2021_lemma3_3
import Theorems.hex_f4.hex_a9.Thm_Noba2021_Bridges_originalBarrierFiniteGeneratorLedger
import Theorems.hex_03.hex_a2.Thm_Noba2021_Bridges_barrierPerpetualGeneratorLedgerFromFinite
import Theorems.hex_de.hex_a5.Thm_Noba2021_Bridges_barrierStieltjesChargedPathData
import Theorems.hex_ed.hex_4e.Thm_Noba2021_Bridges_bvBarrierLowerCashPureJump
import Theorems.hex_f0.hex_b0.Thm_Noba2021_Bridges_barrierRightSlopeFromRegularLowerOrigin
import Theorems.hex_c7.hex_5b.Thm_Noba2021_Bridges_bvNegativeDriftImmediateLowerPassage
import Theorems.hex_6c.hex_a4.Thm_Noba2021_Bridges_candidatePositiveFromLowerRegularity
import Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
import Theorems.hex_34.hex_48.Thm_Noba2021_lemma3_2
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (q β : ℝ) (hq : 0<q) (hβ : 1<β) (hreg : ExitRegular M q)
    (d e : ℝ → ℝ)
    (a : ℝ) (ha : a=candidate M q β)
    (w : ℝ → ℝ) (hw₀ : w=v M q β a) (hw : Slopes w β)
    (hC : Cline1 w d) (hC' : ¬BV M → Cline2 w d e)
    (hAff : ∀ z≥a,w z=w a+(z-a))
    (hLower : ∀ z≤0,w z=w 0+β*z)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hGen : ∀ t>0,g t=generator M w d e t-q*w t)
    (hGR : ∀ t≥0, ContinuousWithinAt g (Ici t) t)
    (hBound : ∀ B≥0, ∃ C≥0, ∀ t∈Icc (0:ℝ) B, |g t|≤C)
    (b : ℝ) (hb : Eligible M b) (hba : a≤b) :
    ∃ Y : Ω×ℝ → ℝ, Measurable Y ∧
      (∀ᵐ ω ∂P,Y (ω,0)=b ∧ (∀ t≥0,Y (ω,t)∈Icc 0 b) ∧
        ContinuousWithinAt (fun t => Y (ω,t)) (Ici (0:ℝ)) 0) ∧
      v M q β b b-w b =
        ∫ ω, ∫ s in Ici (0:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P := by
  let π := barrier M b b
  have hb₀ : 0≤b := hb.elim le_of_lt (fun h => h.1.ge)
  have HB : b∈Icc 0 b := ⟨hb₀,le_rfl⟩
  let bNN := Real.toNNReal b
  have hb' : (bNN:ℝ)=b := Real.coe_toNNReal _ hb₀
  obtain ⟨Y,A,B,hY,hPath⟩ := Noba2021.Bridges.barrierStieltjesChargedPathData M b b hb HB
  have hπ : Admissible M q b π := by
    rcases hb with hp|⟨he,hBV⟩
    · exact (Noba2021.lemma3_2 P F M hM q hq b b hp).1
    · simpa only [π,he] using (Noba2021.lemma3_3 P F M hM q hq 0 hBV).1
  have hh := (Noba2021.reflection_exists P F M b b hb).1
  have hA : ∀ᵐ ω ∂P, ∀ t,reserve M b π t ω∈Icc 0 (bNN:ℝ) := by
    simpa only [hb'] using hh.2.mono (fun _ ho => ho.1)
  have hYB : ∀ᵐ ω ∂P,∀ t≥0,Y (ω,t)∈Icc 0 b :=
    hPath.mono (fun ω ho => ho.2.2.2.2.2.2.2.2.1)
  have hAt (T : ℝ≥0) : Tendsto (fun t : ℝ => (w t-w 0)/t) (𝓝[>] 0) (𝓝 β) ∨
      ∀ᵐ ω ∂P, ∃ S : Set ℝ,S.Countable ∧ ((B ω).measure.restrict (Ioc 0 (T:ℝ))) Sᶜ=0 := by
    by_cases hDown : ∀ᵐ ω ∂P, firstBelow M.X 0 ω=0
    · left
      have ha' := Noba2021.Bridges.candidatePositiveFromLowerRegularity M hM q hq hreg β hβ hDown
      rw [← ha] at ha'
      exact hw₀.symm ▸ Noba2021.Bridges.barrierRightSlopeFromRegularLowerOrigin M hM q a β hq ha' hDown
    · right
      have hBV : BV M := by
        by_contra hb
        exact hDown ((Noba2021.Bridges.ubvStrictPassageZero M hb).mono (fun _ ho => ho.2))
      have hd : 0≤M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν) := by
        by_contra! h
        exact hDown (Noba2021.Bridges.bvNegativeDriftImmediateLowerPassage M hBV hBig h)
      have H := Noba2021.Bridges.bvBarrierLowerCashPureJump M hM hBV hBig hd b b hb₀ T
      filter_upwards [H,hPath] with ω ⟨S,hS,hμ⟩ ho
      exact ⟨S,hS,ho.2.2.1.symm ▸ hμ⟩
  refine ⟨Y,hY,hPath.mono (fun ω ho => by
    rcases ho with ⟨hEq,hAm,hBm,hSing,hCA,hCB,hR,hL,hU,hA₀,hB₀,hY₀⟩
    exact ⟨hY₀,hU,hR 0⟩),?_⟩
  obtain ⟨C,hC₀,hhC⟩ := hBound b hb₀
  apply Noba2021.Bridges.barrierPerpetualGeneratorLedgerFromFinite M hM q b β b hq hb hb₀ Y hY hYB
    w g hC.1 hg C hC₀ hhC
  intro n
  let T : ℝ≥0 := (n+1:ℕ)
  have hT : 0<T := by unfold T; positivity
  have H := Noba2021.Bridges.originalBarrierFiniteGeneratorLedger M hM hBig q b β hq hβ.le π hπ bNN T hT
    hA w d e hw hC hC' a (by simpa only [hb'] using hba) hAff hLower g hg hGen hGR hBound Y hY A B
    (by simpa only [hb'] using hPath) (hAt T)
  simpa only [T,NNReal.coe_natCast] using H
