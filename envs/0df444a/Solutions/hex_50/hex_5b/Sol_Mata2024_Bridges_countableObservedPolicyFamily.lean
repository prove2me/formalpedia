-- Prove2me | solution 1 for Mata2024.Bridges.countableObservedPolicyFamily
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:36.129744+00:00
-- url     : https://prove2.me/submissions/b9c9ff2e-5dc0-4a14-9214-c841175e3d01

import Theorems.hex_79.hex_ec.Thm_Mata2024_Bridges_transferObservedMAPPolicy
import Theorems.hex_65.hex_73.Thm_Mata2024_Bridges_transferSuffixValidEvent
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E C U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (z : ℕ→ℝ) (ρ : ℕ→Policy Ω) (hρ : ∀ n,switchAdmissible S j (z n) (ρ n))
    (V : ℝ≥0×U→ℝ×E) (hmV : Measurable V) (Ξ₀ Ξ₁ : Ω→U) (hmΞ : Measurable Ξ₀)
    (hV : ∀ᵐ ω ∂S.Pmap j, ∀ t,V (t,Ξ₀ ω) = (S.X t ω,S.H t ω))
    (hV' : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      ContinuousWithinAt (fun s => (V (s,Ξ₁ ω)).1) (Ici t) t)
    (Y : Ω→C×U) (hmY : Measurable Y) (hY : ∀ ω,(Y ω).2 = Ξ₁ ω)
    (μ : Measure C) (hLaw : ((S.Pmap i).restrict {ω | S.state 1 ω = j}).map Y =
      μ.prod ((S.Pmap j).map Ξ₀) ∨ S.Pmap i {ω | S.state 1 ω = j} = 0) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C₀ (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ (g h : ℕ→(t : ℝ≥0)→(Iic t→ℝ×E)→ℝ) (L R : ℕ→ℝ≥0×U→ℝ),
      (∀ n t, Measurable (g n t)) ∧ (∀ n t, Measurable (h n t)) ∧
      (∀ n, Measurable (L n)) ∧ (∀ n, Measurable (R n)) ∧
      (∀ n t u, L n (t,u) = limUnder atTop (fun m => g n (d m (C₀ m t)) (fun s => V (s.val,u)))) ∧
      (∀ n t u, R n (t,u) = limUnder atTop (fun m => h n (d m (C₀ m t)) (fun s => V (s.val,u)))) ∧
      (∀ᵐ ω ∂S.Pmap j, ∀ n t, L n (t,Ξ₀ ω) = (ρ n).L t ω ∧ R n (t,Ξ₀ ω) = (ρ n).R t ω) ∧
      (∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ n,
        Monotone (fun t => L n (t,Ξ₁ ω)) ∧ Monotone (fun t => R n (t,Ξ₁ ω)) ∧
        0 ≤ L n (0,Ξ₁ ω) ∧ 0 ≤ R n (0,Ξ₁ ω) ∧
        (∀ t,ContinuousWithinAt (fun s => L n (s,Ξ₁ ω)) (Ici t) t) ∧
        (∀ t,ContinuousWithinAt (fun s => R n (s,Ξ₁ ω)) (Ici t) t) ∧
        ∀ t, 0 ≤ z n+(V (t,Ξ₁ ω)).1-L n (t,Ξ₁ ω)+R n (t,Ξ₁ ω)) := by
  dsimp only
  let T : Set Ω := {ω | S.state 1 ω = j}
  let ν := (S.Pmap j).map Ξ₀
  letI : IsProbabilityMeasure (S.Pmap j) := (hS.2.2.1 j).2.1
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmΞ.aemeasurable
  have hmT : MeasurableSet T := (hS.2.1 {j}).preimage (hS.2.2.2.1 1).1
  have H (n : ℕ) := Mata2024.Bridges.transferObservedMAPPolicy S hS j (z n) (ρ n)
    (hρ n) V hmV Ξ₀ hmΞ hV
  choose g h L R hg hh hmL hmR hL hR hRead K hmK hK hGeom using H
  refine ⟨g,h,L,R,hg,hh,hmL,hmR,hL,hR,ae_all_iff.mpr hRead,?_⟩
  have hAll (n : ℕ) : ∀ᵐ ω ∂(S.Pmap i).restrict T, Ξ₁ ω ∈ K n := by
    rcases hLaw with hLaw | hZero
    · have H := Mata2024.Bridges.transferSuffixValidEvent (S.Pmap i) T Y hmY μ ν hLaw (K n) (hmK n) (hK n)
      simpa only [hY] using H
    · rw [Measure.restrict_eq_zero.mpr hZero]
      simp
  have ho : ∀ᵐ ω ∂S.Pmap i, ω ∈ T → ∀ n, Ξ₁ ω ∈ K n :=
    (ae_restrict_iff' hmT).mp (ae_all_iff.mpr hAll)
  filter_upwards [ho,hV'] with ω ho hV' hj n
  exact hGeom n _ (ho hj n) (hV' hj)
