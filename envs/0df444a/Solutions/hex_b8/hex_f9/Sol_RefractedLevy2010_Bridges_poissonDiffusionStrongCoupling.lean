-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonDiffusionStrongCoupling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:36:14.076046+00:00
-- url     : https://prove2.me/submissions/6ec4fcd8-36f4-4162-b5d6-743f3237bf2e

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Theorems.hex_55.hex_cb.Thm_RefractedLevy2010_Bridges_poissonScaledCTightCoupling
import Theorems.hex_96.hex_82.Thm_RefractedLevy2010_Bridges_poissonCoupledLimitFDD

open MeasureTheory ProbabilityTheory Set Filter BellWilliams2001.ThresholdPolicy RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B Q) :
    ∃ (ι : ℕ → ℕ), StrictMono ι ∧
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (R : Measure Ω₁),
      IsProbabilityMeasure R ∧ ∃ (Y : ℕ → ℝ≥0 → Ω₁ → ℝ) (G : ℝ≥0 → Ω₁ → ℝ),
      IsPreBrownianReal G R ∧
      (∀ n,IdentDistrib (fun ω t => Y n t ω)
        (fun ω (t : ℝ≥0) => (N ω (((ι n):ℝ)^2*t)-((ι n):ℝ)^2*t)/(ι n:ℝ)) R P) ∧
      (∀ n ω,IsCadlag (fun t => Y n t.toNNReal ω)) ∧
      (∀ᵐ ω ∂ R, ∀ K : ℝ≥0,∀ e>0,∀ᶠ n in atTop,
        ∀ t≤K,|Y n t ω-G t ω|<e) := by
  classical
  let B' (t : ℝ≥0) (ω : Ω') := if Continuous (B · ω) then B t ω else 0
  have hBc (ω : Ω') : Continuous (B' · ω) := by
    by_cases h : Continuous (B · ω)
    · simpa only [B',if_pos h] using h
    · simp only [B',if_neg h,continuous_const]
  have hB' : IsBrownianReal B' Q := by
    refine ⟨hB.toIsPreBrownianReal.congr (fun t => ?_),.of_forall hBc⟩
    filter_upwards [hB.cont] with ω hω
    simp only [B',if_pos hω]
  obtain ⟨ψ,hψ,Ω₂,m₂,Q₂,Z,hQ₂,hZc,Ω₁,m₁,R,Y,G,hR,hY,hG,hYcad,hConv⟩ :=
    Bridges.poissonScaledCTightCoupling P Q N hN B' hB' hBc
  letI := m₁
  letI := hR
  obtain ⟨j,hj⟩ := eventually_atTop.mp hY
  let κ (n : ℕ) := j+n
  let ι := ψ ∘ κ
  have hκ : StrictMono κ := fun _ _ h => Nat.add_lt_add_left h _
  have hι : StrictMono ι := hψ.comp hκ
  have hY' (n : ℕ) := hj (κ n) (Nat.le_add_right _ _)
  have Eval (t : ℝ≥0) : Measurable (fun p : ℝ≥0 → Fin 1 → ℝ => p t 0) :=
    (measurable_pi_apply (0:Fin 1)).comp (measurable_pi_apply t)
  have hYmeas (n : ℕ) (t : ℝ≥0) : AEMeasurable (fun ω => Y (κ n) ω t 0) R :=
    (Eval t).comp_aemeasurable (hY' n).aemeasurable_fst
  have hGmeas (t : ℝ≥0) : AEMeasurable (fun ω => G ω t 0) R :=
    (Eval t).comp_aemeasurable hG.aemeasurable_fst
  have hConv' : ∀ᵐ ω ∂ R, ∀ t : ℝ,0≤t →
      Tendsto (fun n => supDist (Y (κ n) ω) (G ω) t) atTop (𝓝 0) :=
    hConv.mono fun ω hω t ht => (hω t ht).comp hκ.tendsto_atTop
  have hGB := Bridges.poissonCoupledLimitFDD P Q R N hN B' hB' hBc ι hι
    (fun n => Y (κ n)) G (.of_forall hY') hYmeas hGmeas hConv'
  let Y' (n : ℕ) (t : ℝ≥0) (ω : Ω₁) := Y (κ n) ω t 0
  let G' (t : ℝ≥0) (ω : Ω₁) := G ω t 0
  refine ⟨ι,hι,Ω₁,m₁,R,hR,Y',G',hGB,?_,?_,?_⟩
  · intro n
    exact (hY' n).comp (measurable_pi_lambda _ fun t =>
      (measurable_pi_apply (0:Fin 1)).comp (measurable_pi_apply t))
  · intro n ω
    have hE : ∀ t : ℝ, 0≤t → Y' n t.toNNReal ω = Y (κ n) ω t 0 := by
      intro t ht
      dsimp only [Y']
      rw [Real.coe_toNNReal _ ht]
    have H := hYcad (κ n) ω 0
    refine ⟨fun t ht => ?_,fun t ht => ?_⟩
    · refine (H.1 t ht).congr (fun s hs => hE s (ht.trans hs)) ?_
      exact hE t ht
    · obtain ⟨r,hr⟩ := H.2 t ht
      refine ⟨r,hr.congr' ?_⟩
      filter_upwards [(show ∀ᶠ s : ℝ in 𝓝 t, 0 < s from Ioi_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs
      exact (hE s hs.le).symm
  · filter_upwards [hConv'] with ω hw
    intro K e he
    filter_upwards [(tendsto_order.mp (hw K K.2)).2 (ENNReal.ofReal e)
      (ENNReal.ofReal_pos.mpr he)] with n hn t ht
    have hD : ENNReal.ofReal |Y' n t ω-G' t ω| ≤ supDist (Y (κ n) ω) (G ω) K := by
      unfold supDist
      refine le_iSup_of_le ((t:ℝ)) (le_iSup_of_le (show (t:ℝ)∈Icc (0:ℝ) (K:ℝ) from ⟨t.2,NNReal.coe_le_coe.mpr ht⟩) ?_)
      simp only [Fin.sum_univ_one,Y',G']
      exact le_rfl
    exact (ENNReal.ofReal_lt_ofReal_iff he).mp (hD.trans_lt hn)
