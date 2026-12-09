-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.profileDifferentiability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:20:08.301081+00:00
-- url     : https://prove2.me/submissions/bc9bf8ac-7086-4fe6-b553-f17bc9a8d3f1

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_d9.hex_d3.Thm_Renaud2019_Parisian_Bridges_contDiffPiecewiseFit
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (W : ℝ → ℝ) (S : Set ℝ) (hS : UniqueDiffOn ℝ S) (b : ℝ)
    (hgb : 0 < parisianDeriv L p q W b) :
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    let f := barrierProfile L p q W b
    (∀ y ∈ S, HasDerivWithinAt Z (g y) S y) →
    ContinuousOn g S →
    ContDiffOn ℝ 1 f S ∧
    (∀ y ∈ S, derivWithin f S y = if y ≤ b then g y/g b else 1) ∧
    ∀ d : ℝ → ℝ, (∀ y ∈ S, HasDerivWithinAt g (d y) S y) →
      (b ∈ S → d b = 0) → ContinuousOn d S → ContDiffOn ℝ 2 f S := by
  dsimp only
  intro hZ hcG
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  let f := barrierProfile L p q W b
  let u (y : ℝ) := Z y/g b
  let v (y : ℝ) := y-b+Z b/g b
  let u' (y : ℝ) := g y/g b
  let v' (_ : ℝ) : ℝ := 1
  have H := Bridges.contDiffPiecewiseFit S hS b u v u' v'
    (fun y hy => (hZ y hy).div_const _) (fun y _ => ((hasDerivAt_id y).sub_const b).add_const (Z b/g b)
      |>.hasDerivWithinAt)
    (fun _ => by simp [u,v]) (fun _ => by have hx : g b ≠ 0 := hgb.ne'; simp [u',v',hx])
    (hcG.div_const _) continuousOn_const
  refine ⟨H.1,H.2.1,?_⟩
  intro d hd hD hc
  exact H.2.2 (fun y => d y/g b) (fun _ => 0)
    (fun y hy => (hd y hy).div_const _) (fun y _ => hasDerivWithinAt_const y S 1)
    (fun hb => by simp [hD hb]) (hc.div_const _) continuousOn_const
