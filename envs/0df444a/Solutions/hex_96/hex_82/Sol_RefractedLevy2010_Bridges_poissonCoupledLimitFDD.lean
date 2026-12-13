-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonCoupledLimitFDD
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:43:31.754323+00:00
-- url     : https://prove2.me/submissions/40e1d4bd-1fd5-4f42-88a9-92d606cfded8

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Theorems.hex_59.hex_08.Thm_RefractedLevy2010_Bridges_poissonDiffusionFiniteMarginals
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths

open MeasureTheory ProbabilityTheory Set Filter BellWilliams2001.ThresholdPolicy
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω Ω' Ω'' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    (P : Measure Ω) (Q : Measure Ω') (R : Measure Ω'')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B Q) (hBc : ∀ ω,Continuous (B · ω))
    (ι : ℕ → ℕ) (hι : StrictMono ι)
    (Y : ℕ → Ω'' → ℝ → Fin 1 → ℝ) (Ylim : Ω'' → ℝ → Fin 1 → ℝ)
    (hY : ∀ᶠ n in atTop, IdentDistrib (fun ω (t : ℝ≥0) => Y n ω t)
      (fun ω (t : ℝ≥0) (_ : Fin 1) =>
        (N ω (((ι n):ℝ)^2*t)-((ι n):ℝ)^2*t)/(ι n:ℝ)) R P)
    (hYm : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Y n ω t 0) R)
    (hZm : ∀ (t : ℝ≥0), AEMeasurable (fun ω => Ylim ω t 0) R)
    (hConv : ∀ᵐ ω ∂ R, ∀ t : ℝ, 0≤t →
      Tendsto (fun n => supDist (Y n ω) (Ylim ω) t) atTop (𝓝 0)) :
    IsPreBrownianReal (fun t ω => Ylim ω t 0) R := by
  refine ⟨fun I => ?_⟩
  let f (n : ℕ) (ω : Ω'') (i : I) := Y n ω i 0
  let z (ω : Ω'') (i : I) := Ylim ω i 0
  let g (n : ℕ) (ω : Ω) (i : I) :=
    (N ω (((ι n):ℝ)^2*(i:ℝ≥0))-((ι n):ℝ)^2*(i:ℝ≥0))/(ι n:ℝ)
  let b (ω : Ω') (i : I) := B i ω
  have hf : ∀ n,AEMeasurable (f n) R := fun n => aemeasurable_pi_lambda _ fun i => hYm n i
  have hz : AEMeasurable z R := aemeasurable_pi_lambda _ fun i => hZm i
  have hFL : TendstoInDistribution f atTop z (fun _ => R) R := by
    apply tendstoInDistribution_of_ae_tendsto hf hz
    filter_upwards [hConv] with ω hw
    apply tendsto_pi_nhds.mpr
    intro i
    rw [Metric.tendsto_nhds]
    intro e he
    have H := (tendsto_order.mp (hw i (i:ℝ≥0).2)).2 (ENNReal.ofReal e) (ENNReal.ofReal_pos.mpr he)
    filter_upwards [H] with n hn
    have hE : ENNReal.ofReal |f n ω i-z ω i| ≤ supDist (Y n ω) (Ylim ω) (i:ℝ≥0) := by
      have hh : ENNReal.ofReal (∑ j,|Y n ω i j-Ylim ω i j|) ≤
          supDist (Y n ω) (Ylim ω) (i:ℝ≥0) := by
        unfold supDist
        exact le_iSup_of_le (i:ℝ≥0).1
          (le_iSup (fun _ : ((i:ℝ≥0):ℝ) ∈ Icc (0:ℝ) ((i:ℝ≥0):ℝ) => ENNReal.ofReal
            (∑ j,|Y n ω i j-Ylim ω i j|)) ⟨(i:ℝ≥0).2,le_rfl⟩)
      simpa only [Fin.sum_univ_one,f,z] using hh
    exact (ENNReal.ofReal_lt_ofReal_iff he).mp (by simpa only [Real.dist_eq] using hE.trans_lt hn)
  have hD := RefractedLevy2010.Bridges.poissonDiffusionFiniteMarginals P Q N hN B hB hBc I
  have hD' : TendstoInDistribution g atTop b (fun _ => P) Q :=
    ⟨fun n => hD.forall_aemeasurable (ι n),hD.aemeasurable_limit,hD.tendsto.comp hι.tendsto_atTop⟩
  have hF : ∀ᶠ n in atTop, R.map (f n) = P.map (g n) := by
    let E' (r : ℝ≥0 → Fin 1 → ℝ) (i : I) := r i 0
    have hE' : Measurable E' :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply 0).comp (measurable_pi_apply (i:ℝ≥0))
    filter_upwards [hY] with n hn
    exact (hn.comp hE').map_eq
  have hFD : TendstoInDistribution f atTop b (fun _ => R) Q := by
    refine ⟨hf,hD'.aemeasurable_limit,hD'.tendsto.congr' ?_⟩
    filter_upwards [hF] with n hn
    exact Subtype.ext hn.symm
  have hSame := tendstoInDistribution_unique f hFL hFD
  exact ⟨hz,hSame.trans (hB.hasLaw I).map_eq⟩
