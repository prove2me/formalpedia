-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonScaledCTightCoupling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:51:25.965156+00:00
-- url     : https://prove2.me/submissions/ad034a74-531c-4638-b422-3e06883728cc

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Theorems.hex_28.hex_04.Thm_RankBasedSDI_LoadBalancing_ctight_subseq_coupling
import Theorems.hex_42.hex_96.Thm_RefractedLevy2010_Bridges_poissonGridInterpolantsCTight
import Theorems.hex_68.hex_d7.Thm_RefractedLevy2010_Bridges_poissonScaledUniformMesh
import Theorems.hex_6d.hex_3b.Thm_RefractedLevy2010_Bridges_ctightUnderSmallUniformError

open MeasureTheory ProbabilityTheory Set Filter
open BellWilliams2001.ThresholdPolicy
open scoped Topology NNReal ENNReal
noncomputable section

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B Q)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) :
    let Z (n : ℕ) (ω : Ω) (t : ℝ) (_ : Fin 1) :=
      (N ω ((n:ℝ)^2*t)-(n:ℝ)^2*t)/(n:ℝ)
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (R : Measure Ω'')
      (Zlim : Ω'' → ℝ → Fin 1 → ℝ), IsProbabilityMeasure R ∧
      (∀ ω (i : Fin 1), ContinuousOn (fun t => Zlim ω t i) (Set.Ici 0)) ∧
      BellWilliams2001.ThresholdPolicy.CouplingConverges P R (fun k => Z (ψ k)) Zlim := by
  intro Z
  let L (n : ℕ) (ω : Ω) (t : ℝ) (_ : Fin 1) :=
    let u := (n:ℝ)^2*t
    let k : ℝ := (⌊u⌋₊ : ℕ)
    let s := u-k
    ((1-s)*(N ω k-k)+s*(N ω (k+1)-(k+1)))/(n:ℝ)
  have hL : RankBasedSDI.LoadBalancing.IsCTight P L :=
    RefractedLevy2010.Bridges.poissonGridInterpolantsCTight P Q N hN B hB hBc
  have hZ : RankBasedSDI.LoadBalancing.IsCTight P Z :=
    RefractedLevy2010.Bridges.ctightUnderSmallUniformError P L Z hL
      (RefractedLevy2010.Bridges.poissonScaledUniformMesh P N hN)
  refine RankBasedSDI.LoadBalancing.ctight_subseq_coupling P Z (fun n t => ?_) (fun n => .of_forall (fun ω i => ?_)) hZ
  · exact (measurable_pi_lambda _ fun i => ((hN.meas _).sub_const _).div_const _).aemeasurable
  have hcad := hN.cadlag ω
  have hc : 0 ≤ (n:ℝ)^2 := sq_nonneg _
  by_cases hn : n = 0
  · subst n
    simp only [Z,Nat.cast_zero,div_zero]
    exact ⟨fun t ht => continuousWithinAt_const,fun t ht => ⟨0,tendsto_const_nhds⟩⟩
  have hp : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
  have hcT (t : ℝ) :
      Tendsto (fun s : ℝ => (n:ℝ)^2*s) (𝓝[≥] t) (𝓝[≥] ((n:ℝ)^2*t)) :=
    (show ContinuousAt (fun s : ℝ => (n:ℝ)^2*s) t from by fun_prop).continuousWithinAt.tendsto_nhdsWithin
      (fun s hs => mul_le_mul_of_nonneg_left hs hc)
  have hcL (t : ℝ) :
      Tendsto (fun s : ℝ => (n:ℝ)^2*s) (𝓝[<] t) (𝓝[<] ((n:ℝ)^2*t)) :=
    (show ContinuousAt (fun s : ℝ => (n:ℝ)^2*s) t from by fun_prop).continuousWithinAt.tendsto_nhdsWithin
      (fun s hs => mul_lt_mul_of_pos_left hs hp)
  constructor
  · intro t ht
    have h := (hcad.1 _ (mul_nonneg hc ht)).tendsto.comp (hcT t)
    exact (h.sub (continuous_const.mul continuous_id).continuousWithinAt.tendsto).div_const _
  · intro t ht
    obtain ⟨j,hj⟩ := hcad.2 ((n:ℝ)^2*t) (mul_pos hp ht)
    refine ⟨(j-(n:ℝ)^2*t)/(n:ℝ),?_⟩
    have hv : Tendsto (fun s : ℝ => (n:ℝ)^2*s) (𝓝[<] t) (𝓝 ((n:ℝ)^2*t)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ((hj.comp (hcL t)).sub hv).div_const _
