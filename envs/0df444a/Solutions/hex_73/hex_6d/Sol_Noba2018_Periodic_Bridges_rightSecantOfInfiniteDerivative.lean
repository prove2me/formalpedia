-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.rightSecantOfInfiniteDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:27:23.268598+00:00
-- url     : https://prove2.me/submissions/9f0d0c8d-c1b5-45b3-adb8-96c0fee0b470

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.LeftRightNhds
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ)
    (hc : ContinuousOn f (Ici 0))
    (hlim : Tendsto (deriv f) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun x : ℝ => (f x-f 0)/x) (𝓝[>] (0 : ℝ)) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hE : {x : ℝ | max M 1 ≤ deriv f x} ∈ 𝓝[>] (0 : ℝ) :=
    tendsto_atTop.1 hlim (max M 1)
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hE
  filter_upwards [Ioc_mem_nhdsGT hδ] with x hx
  have hdf : DifferentiableOn ℝ f (Ioo 0 x) := by
    intro y hy
    have hPos : 0 < deriv f y := zero_lt_one.trans_le
      ((le_max_right M 1).trans (show max M 1 ≤ deriv f y from hs ⟨hy.1,hy.2.le.trans hx.2⟩))
    exact (differentiableAt_of_deriv_ne_zero hPos.ne').differentiableWithinAt
  obtain ⟨y,hy,hye⟩ := exists_deriv_eq_slope f hx.1 (hc.mono fun _ hz => hz.1) hdf
  simp only [sub_zero] at hye
  rw [← hye]
  exact (le_max_left M 1).trans (show max M 1 ≤ deriv f y from hs ⟨hy.1,hy.2.le.trans hx.2⟩)
