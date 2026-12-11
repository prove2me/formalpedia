-- Prove2me | solution 1 for Mata2024.Bridges.transferObservedMAPPolicy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:28.156499+00:00
-- url     : https://prove2.me/submissions/4f628749-1537-42c3-8c74-0c1b75e2bbe9

import Theorems.hex_24.hex_c8.Thm_Mata2024_Bridges_switchAdaptedPolicyPrefixVersions
import Theorems.hex_f8.hex_3c.Thm_Mata2024_Bridges_rawStrictDyadicEvaluation
import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Theorems.hex_fb.hex_ba.Thm_Mata2024_Bridges_rawDyadicPolicyValidity
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S) (j : E) (x : ℝ)
    (ρ : Policy Ω) (hρ : switchAdmissible S j x ρ)
    (V : ℝ≥0×U→ℝ×E) (hmV : Measurable V) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (hV : ∀ᵐ ω ∂S.Pmap j, ∀ t,V (t,Ξ ω) = (S.X t ω,S.H t ω)) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ (g h : (t : ℝ≥0)→(Iic t→ℝ×E)→ℝ) (L R : ℝ≥0×U→ℝ),
      (∀ t, Measurable (g t)) ∧ (∀ t, Measurable (h t)) ∧ Measurable L ∧ Measurable R ∧
      (∀ t u, L (t,u) = limUnder atTop (fun n => g (d n (C n t)) (fun s => V (s.val,u)))) ∧
      (∀ t u, R (t,u) = limUnder atTop (fun n => h (d n (C n t)) (fun s => V (s.val,u)))) ∧
      (∀ᵐ ω ∂S.Pmap j, ∀ t, L (t,Ξ ω) = ρ.L t ω ∧ R (t,Ξ ω) = ρ.R t ω) ∧
      ∃ K : Set U, MeasurableSet K ∧ ((S.Pmap j).map Ξ) Kᶜ = 0 ∧
        ∀ u ∈ K, (∀ t, ContinuousWithinAt (fun s => (V (s,u)).1) (Ici t) t) →
          Monotone (fun t => L (t,u)) ∧ Monotone (fun t => R (t,u)) ∧
          0 ≤ L (0,u) ∧ 0 ≤ R (0,u) ∧
          (∀ t,ContinuousWithinAt (fun s => L (s,u)) (Ici t) t) ∧
          (∀ t,ContinuousWithinAt (fun s => R (s,u)) (Ici t) t) ∧
          ∀ t, 0 ≤ x+(V (t,u)).1-L (t,u)+R (t,u) := by
  dsimp only
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  obtain ⟨g,hg,hGL⟩ := Mata2024.Bridges.switchAdaptedPolicyPrefixVersions S hS j ρ.L hρ.1.1
  obtain ⟨h,hh,hGR⟩ := Mata2024.Bridges.switchAdaptedPolicyPrefixVersions S hS j ρ.R hρ.1.2.1
  let A (t : ℝ≥0) (u : U) := g t (fun s => V (s.val,u))
  let B (t : ℝ≥0) (u : U) := h t (fun s => V (s.val,u))
  let L (z : ℝ≥0×U) := limUnder atTop (fun n => A (d n (C n z.1)) z.2)
  let R (z : ℝ≥0×U) := limUnder atTop (fun n => B (d n (C n z.1)) z.2)
  have hmA (t : ℝ≥0) : Measurable (A t) := (hg t).comp
    (measurable_pi_lambda _ (fun s => hmV.comp (measurable_const.prodMk measurable_id)))
  have hmB (t : ℝ≥0) : Measurable (B t) := (hh t).comp
    (measurable_pi_lambda _ (fun s => hmV.comp (measurable_const.prodMk measurable_id)))
  let e (v : ℕ×ℕ) := d v.1 v.2
  let K : Set U := {u |
    (∀ k l : ℕ×ℕ, e k ≤ e l → A (e k) u ≤ A (e l) u ∧ B (e k) u ≤ B (e l) u) ∧
      ∀ k : ℕ×ℕ, 0 ≤ A (e k) u ∧ 0 ≤ B (e k) u ∧ 0 ≤ x+(V (e k,u)).1-A (e k) u+B (e k) u}
  have hK := Mata2024.Bridges.rawDyadicPolicyValidity A B (fun t u => (V (t,u)).1) (fun _ => x)
    hmA hmB (fun _ => measurable_fst.comp (hmV.comp (measurable_const.prodMk measurable_id))) measurable_const
  have hmK : MeasurableSet K := hK.1
  have hPV (t : ℝ≥0) : ∀ᵐ ω ∂S.Pmap j, A t (Ξ ω) = ρ.L t ω ∧ B t (Ξ ω) = ρ.R t ω := by
    filter_upwards [hGL t,hGR t,hV] with ω hl hr hv
    exact ⟨(congrArg (g t) (funext (fun s => hv s.val))).trans hl.symm,
      (congrArg (h t) (funext (fun s => hv s.val))).trans hr.symm⟩
  have hp : ∀ᵐ ω ∂S.Pmap j, Ξ ω ∈ K := by
    have H := ae_all_iff.mpr (fun k : ℕ×ℕ => hPV (e k))
    filter_upwards [H,hρ.1.2.2,hρ.2.1,hV] with ω ho hP hRes hV
    refine ⟨fun k l h => ?_,fun k => ?_⟩
    · rw [(ho k).1,(ho l).1,(ho k).2,(ho l).2]
      exact ⟨hP.1 h,hP.2.1 h⟩
    · rw [(ho k).1,(ho k).2,hV (e k)]
      exact ⟨hP.2.2.1.trans (hP.1 bot_le),hP.2.2.2.1.trans (hP.2.1 bot_le),hRes (e k)⟩
  have hq : ((S.Pmap j).map Ξ) Kᶜ = 0 := by
    have H := (ae_map_iff hmΞ.aemeasurable hmK).mpr hp
    exact ae_iff.mp H
  refine ⟨g,h,L,R,hg,hh,Mata2024.Bridges.rawStrictDyadicEvaluation A hmA,
    Mata2024.Bridges.rawStrictDyadicEvaluation B hmB,fun _ _ => rfl,fun _ _ => rfl,?_,K,hmK,hq,?_⟩
  · have H := ae_all_iff.mpr (fun k : ℕ×ℕ => hPV (e k))
    filter_upwards [H,hρ.1.2.2] with ω ho hP
    intro t
    have ht := (Mata2024.Bridges.strictDyadicApproximants).2 t
    have hd : Tendsto (fun n => d n (C n t)) atTop (𝓝[Ici t] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht.2,Eventually.of_forall (fun n => (ht.1 n).le)⟩
    have he (n : ℕ) := ho (n,C n t)
    refine ⟨?_,?_⟩
    · change limUnder atTop (fun n => A (d n (C n t)) (Ξ ω)) = _
      exact ((((hP.2.2.2.2.1 t).tendsto.comp hd).congr'
        (Eventually.of_forall (fun n => (he n).1.symm)))).limUnder_eq
    · change limUnder atTop (fun n => B (d n (C n t)) (Ξ ω)) = _
      exact ((((hP.2.2.2.2.2 t).tendsto.comp hd).congr'
        (Eventually.of_forall (fun n => (he n).2.symm)))).limUnder_eq
  · exact hK.2
