-- Prove2me | solution 1 for Mata2024.Bridges.conditionedSwitchPolicyGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:00:45.190484+00:00
-- url     : https://prove2.me/submissions/bf6a5275-d323-4807-a878-75e7277e3a4f

import Theorems.hex_fb.hex_ba.Thm_Mata2024_Bridges_rawDyadicPolicyValidity
import Theorems.hex_a8.hex_d0.Thm_Mata2024_Bridges_rawDyadicRegulatorRegularization
import Theorems.hex_0d.hex_81.Thm_Mata2024_Bridges_conditionedRawValidEvent
import Theorems.hex_8a.hex_6c.Thm_Mata2024_Bridges_adaptedTimingLimit
import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E C U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (μ : Measure C) (Y : Ω→C×U) (hmY : Measurable Y) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (hLaw : ((S.Pmap i).restrict {ω | S.state 1 ω = j}).map Y = μ.prod ((S.Pmap j).map Ξ))
    (A B X : ℝ≥0→(C×U)→ℝ) (x : C→ℝ)
    (hmA : ∀ t, Measurable (A t)) (hmB : ∀ t, Measurable (B t))
    (hmX : ∀ t, Measurable (X t)) (hmx : Measurable x)
    (ha : ∀ c : C, Adapted (S.Fmap j) (fun t ω => A t (c,Ξ ω)))
    (hb : ∀ c : C, Adapted (S.Fmap j) (fun t ω => B t (c,Ξ ω)))
    (hX : ∀ᵐ ω ∂S.Pmap j, ∀ c t, X t (c,Ξ ω) = S.X t ω)
    (hCd : ∀ᵐ ω ∂S.Pmap j, ∀ t, ContinuousWithinAt (fun s => S.X s ω) (Ici t) t)
    (hGood : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j →
      Monotone (fun t=> A t (Y ω)) ∧ Monotone (fun t => B t (Y ω)) ∧
        0 ≤ A 0 (Y ω) ∧ 0 ≤ B 0 (Y ω) ∧
        ∀ t, 0 ≤ x (Y ω).1 + X t (Y ω)-A t (Y ω)+B t (Y ω)) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let N (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    let L (z : ℝ≥0×(C×U)) := limUnder atTop (fun n => A (d n (N n z.1)) z.2)
    let R (z : ℝ≥0×(C×U)) := limUnder atTop (fun n => B (d n (N n z.1)) z.2)
    let ρ (c : C) : Policy Ω := ⟨fun t ω => L (t,c,Ξ ω),fun t ω => R (t,c,Ξ ω)⟩
    ∀ᵐ c ∂μ, IsPolicy (P:=S.Pmap j) (F:=S.Fmap j) (ρ c) ∧
      ∀ᵐ ω ∂S.Pmap j, ∀ t, 0 ≤ switchReserve S (x c) (ρ c) t ω := by
  dsimp only
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let N (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  let u (n : ℕ) (t : ℝ≥0) := d n (N n t)
  let e (z : ℕ×ℕ) := d z.1 z.2
  let L (z : ℝ≥0×(C×U)) := limUnder atTop (fun n => A (u n z.1) z.2)
  let R (z : ℝ≥0×(C×U)) := limUnder atTop (fun n => B (u n z.1) z.2)
  let ρ (c : C) : Policy Ω := ⟨fun t ω => L (t,c,Ξ ω),fun t ω => R (t,c,Ξ ω)⟩
  let K : Set (C×U) := {u |
    (∀ k l : ℕ×ℕ, e k ≤ e l → A (e k) u ≤ A (e l) u ∧ B (e k) u ≤ B (e l) u) ∧
      ∀ k : ℕ×ℕ, 0 ≤ A (e k) u ∧ 0 ≤ B (e k) u ∧ 0 ≤ x u.1+X (e k) u-A (e k) u+B (e k) u}
  let T : Set Ω := {ω | S.state 1 ω = j}
  let F := S.Fmap j
  have H := hS
  obtain ⟨_,hE,_,hZ,_,_,_,_,_,_,_,_,hF⟩ := H
  letI : F.IsRightContinuous := (hF j).2.2.1
  letI : IsProbabilityMeasure (S.Pmap j) := (hS.2.2.1 j).2.1
  letI : IsProbabilityMeasure ((S.Pmap j).map Ξ) := Measure.isProbabilityMeasure_map hmΞ.aemeasurable
  have hmT : MeasurableSet T := (hE {j}).preimage (hZ 1).1
  have ht (t : ℝ≥0) : Tendsto (fun n => u n t) atTop (𝓝 t) :=
    ((Mata2024.Bridges.strictDyadicApproximants).2 t).2
  have hNa (c : C) : Adapted F (ρ c).L :=
    Mata2024.Bridges.adaptedTimingLimit F (fun t ω => A t (c,Ξ ω)) (ha c) u ht
  have hNb (c : C) : Adapted F (ρ c).R :=
    Mata2024.Bridges.adaptedTimingLimit F (fun t ω => B t (c,Ξ ω)) (hb c) u ht
  have hK := Mata2024.Bridges.rawDyadicPolicyValidity A B X (x ∘ Prod.fst) hmA hmB hmX
    (hmx.comp measurable_fst)
  have hKm : MeasurableSet K := hK.1
  have hPre : ∀ᵐ ω ∂(S.Pmap i).restrict T, Y ω ∈ K := by
    filter_upwards [ae_restrict_of_ae hGood,ae_restrict_mem hmT] with ω ho hT
    have H := ho hT
    exact ⟨fun k l h => ⟨H.1 h,H.2.1 h⟩,
      fun k => ⟨H.2.2.1.trans (H.1 bot_le),H.2.2.2.1.trans (H.2.1 bot_le),H.2.2.2.2 (e k)⟩⟩
  have hTail := Mata2024.Bridges.conditionedRawValidEvent (S.Pmap i) T μ ((S.Pmap j).map Ξ)
    Y hmY hLaw K hKm hPre
  filter_upwards [hTail] with c hc
  have H : ∀ᵐ ω ∂S.Pmap j, (c,Ξ ω) ∈ K := ae_of_ae_map hmΞ.aemeasurable hc
  have hE : ∀ᵐ ω ∂S.Pmap j,
      (Monotone (fun t => (ρ c).L t ω) ∧ Monotone (fun t => (ρ c).R t ω) ∧
        0 ≤ (ρ c).L 0 ω ∧ 0 ≤ (ρ c).R 0 ω ∧
        (∀ t, ContinuousWithinAt (fun s => (ρ c).L s ω) (Ici t) t) ∧
        ∀ t, ContinuousWithinAt (fun s => (ρ c).R s ω) (Ici t) t) ∧
      ∀ t, 0 ≤ switchReserve S (x c) (ρ c) t ω := by
    filter_upwards [H,hX,hCd] with ω hw hx hC
    have e : (fun t => X t (c,Ξ ω)) = fun t => S.X t ω := funext (hx c)
    have h := hK.2 (c,Ξ ω) hw (by rw [e]; exact hC)
    refine ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩,?_⟩
    intro t
    change 0 ≤ x c+S.X t ω-L (t,c,Ξ ω)+R (t,c,Ξ ω)
    rw [← hx c t]
    exact h.2.2.2.2.2.2 t
  exact ⟨⟨hNa c,hNb c,hE.mono (fun _ hw => hw.1)⟩,hE.mono (fun _ hw => hw.2)⟩
