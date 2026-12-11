-- Prove2me | solution 1 for Mata2024.Bridges.switchPrepareFirstLegForSplice
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:16.541781+00:00
-- url     : https://prove2.me/submissions/e11a94dd-b115-4280-bb1f-63ccad99669c

import Theorems.hex_fd.hex_0c.Thm_Mata2024_Bridges_transferSingleRawPolicy
import Theorems.hex_35.hex_c1.Thm_Mata2024_Bridges_adaptedRawWholeFirstPolicy
import Theorems.hex_c1.hex_66.Thm_Mata2024_Bridges_rawStrictPolicyPrefixLocality
import Theorems.hex_23.hex_29.Thm_Mata2024_Bridges_adaptedFirstSettlement
import Theorems.hex_77.hex_78.Thm_Mata2024_Bridges_rawPolicyLegSettlement
import Theorems.hex_dc.hex_b7.Thm_Mata2024_Bridges_switchFirstVisibleAtHold
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (ρ : Policy Ω) (hρ : Admissible (S.single i) (S.q i+exitRate S i) x ρ) :
    ∃ (L R B : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (O P : ℝ≥0→Ω→ℝ),
      Measurable L ∧ Measurable R ∧ Measurable B ∧
      Adapted (S.Fmap i) O ∧ Adapted (S.Fmap i) P ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
        O t ω = L (t,S.driver (0,i) ω) ∧ P t ω = R (t,S.driver (0,i) ω)) ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ t,
        L (t,fun s => (S.single i).X s ω) = ρ.L t ω ∧ R (t,fun s => (S.single i).X s ω) = ρ.R t ω) ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ T > (0:ℝ≥0),
        B (T,fun t => (S.single i).X t ω) =
          x+(S.single i).X T ω-leftLim (fun a : ℝ => ρ.L a.toNNReal ω) (T:ℝ)+
          leftLim (fun a : ℝ => ρ.R a.toNNReal ω) (T:ℝ)) ∧
      (∀ᵐ ω ∂S.Pmap i,
        let L' (t : ℝ≥0) := L (t,S.driver (0,i) ω)
        let R' (t : ℝ≥0) := R (t,S.driver (0,i) ω)
        Monotone L' ∧ Monotone R' ∧ 0 ≤ L' 0 ∧ 0 ≤ R' 0 ∧
          (∀ t, ContinuousWithinAt L' (Ici t) t) ∧ (∀ t, ContinuousWithinAt R' (Ici t) t) ∧
          ∀ t, 0 ≤ x+S.driver (0,i) ω t-L' t+R' t) ∧
      let l (ω : Ω) := leftLim (fun a : ℝ => L (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
      let r (ω : Ω) := leftLim (fun a : ℝ => R (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
      let y (ω : Ω) := x+S.X (S.hold 0 ω) ω-l ω+r ω
      Adapted (S.Fmap i) (fun t ω => if S.hold 0 ω ≤ t then (l ω,r ω,y ω,S.state 1 ω) else (0,0,0,i)) ∧
        ∀ᵐ ω ∂S.Pmap i, y ω = B (S.hold 0 ω,S.driver (0,i) ω)+S.mark (0,i,S.state 1 ω) ω := by
  letI : IsProbabilityMeasure (S.Psingle i) := (hS.2.2.1 i).1
  have H := hS
  obtain ⟨_,_,_,_,hmD,_,hStep,_,hCd,hLaw,_,_,_⟩ := H
  obtain ⟨g,h,L,R,hmG,hmH,hmL,hmR,hL,hR,ho,hGeometry⟩ :=
    Mata2024.Bridges.transferSingleRawPolicy (S.Psingle i) (S.Pmap i) (S.Fsingle i) (S.single i)
      ρ x (S.q i+exitRate S i) hρ (S.driver (0,i)) (hmD 0 i) (hLaw i 0 i)
      ((hCd i).mono (fun ω h t => ((h 0 i).2 t).1))
  obtain ⟨O,hmO,hO⟩ := Mata2024.Bridges.adaptedRawWholeFirstPolicy S hS i g hmG L hL
  obtain ⟨P,hmP,hP⟩ := Mata2024.Bridges.adaptedRawWholeFirstPolicy S hS i h hmH R hR
  obtain ⟨B,hmB,hB⟩ := Mata2024.Bridges.rawPolicyLegSettlement x L R hmL hmR
  have hHead := Mata2024.Bridges.adaptedFirstSettlement S hS i x L R hmL hmR
    (fun X Y T t ht he => by rw [hL,hL]; exact Mata2024.Bridges.rawStrictPolicyPrefixLocality g X Y T t ht he)
    (fun X Y T t ht he => by rw [hR,hR]; exact Mata2024.Bridges.rawStrictPolicyPrefixLocality h X Y T t ht he)
    (hGeometry.mono (fun _ hw => ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,hw.2.2.2.2.2.1⟩))
  refine ⟨L,R,B,O,P,hmL,hmR,hmB,hmO,hmP,?_,ho,?_,hGeometry,hHead,?_⟩
  · filter_upwards [hO,hP] with ω hl hr
    exact fun t ht => ⟨hl t ht,hr t ht⟩
  · filter_upwards [ho,hρ.1.2.2,(S.single i).levy.cadlag_ae] with ω hw hp hC
    intro T ht
    exact hB T _ ht (fun t => (hC t).1) (fun t => ρ.L t ω) (fun t => ρ.R t ω)
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 (fun t _ => ⟨(hw t).1.symm,(hw t).2.symm⟩)
  · filter_upwards [Mata2024.Bridges.switchFirstVisibleAtHold S hS i,hStep i,hCd i,hGeometry] with ω hv hs hc hg
    have H := hB (S.hold 0 ω) (S.driver (0,i) ω) (hs.2.1 0).1 (fun t => ((hc 0 i).2 t).1)
      (fun t => L (t,S.driver (0,i) ω)) (fun t => R (t,S.driver (0,i) ω))
      hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2.1 (fun _ _ => ⟨rfl,rfl⟩)
    rw [hv.2,H]
    ring
