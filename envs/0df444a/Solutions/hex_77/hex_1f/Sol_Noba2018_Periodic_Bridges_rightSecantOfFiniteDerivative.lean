-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.rightSecantOfFiniteDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:02:42.989668+00:00
-- url     : https://prove2.me/submissions/94c572c6-18d6-4a9d-80a2-46e010770114

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (hc : ContinuousOn f (Ici 0))
    (hlim : Tendsto (deriv f) (𝓝[>] (0 : ℝ)) (𝓝 d)) :
    Tendsto (fun x : ℝ => (f x-f 0)/x) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let e := min ε (d/2)
  have he : 0 < e := lt_min hε (by positivity)
  have hE : {x : ℝ | dist (deriv f x) d < e} ∈ 𝓝[>] (0 : ℝ) :=
    Metric.tendsto_nhds.1 hlim e he
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hE
  filter_upwards [Ioc_mem_nhdsGT hδ] with x hx
  have hdf : DifferentiableOn ℝ f (Ioo 0 x) := by
    intro y hy
    have hcl : dist (deriv f y) d < e := hsub ⟨hy.1,hy.2.le.trans hx.2⟩
    rw [Real.dist_eq,abs_lt] at hcl
    have he' : e ≤ d/2 := min_le_right _ _
    exact (differentiableAt_of_deriv_ne_zero (show deriv f y ≠ 0 by linarith)).differentiableWithinAt
  obtain ⟨y,hy,hye⟩ := exists_deriv_eq_slope f hx.1 (hc.mono fun _ hz => hz.1) hdf
  have he' : e ≤ ε := min_le_left _ _
  simp only [sub_zero] at hye
  rw [← hye]
  exact (hsub ⟨hy.1,hy.2.le.trans hx.2⟩).trans_le he'
