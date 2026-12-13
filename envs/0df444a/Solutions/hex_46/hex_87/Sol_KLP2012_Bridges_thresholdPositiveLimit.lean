-- Prove2me | solution 1 for KLP2012.Bridges.thresholdPositiveLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:24:40.7264+00:00
-- url     : https://prove2.me/submissions/97580fd4-4491-4ecb-b877-066fc0e93ed4

import Mathlib
open Set Filter
open scoped Topology
noncomputable section

theorem solution (G H : ℝ → ℝ) (r b : ℝ) (hr : 0<r)
    (hH : ContinuousWithinAt H (Ici 0) 0)
    (hD : ∀ x>0, deriv H x = r*(H x-G x))
    (hMono : ∀ x>0,∀ y>0,x≤y → deriv H x≤deriv H y)
    (hB : 0<b ↔ ∃ x>0, deriv H x<0) :
    (∀ d : ℝ,Tendsto G (𝓝[>] (0:ℝ)) (𝓝 d) → (0<b ↔ H 0<d)) ∧
    (Tendsto G (𝓝[>] (0:ℝ)) atTop → 0<b) := by
  have hH' : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 (H 0)) :=
    hH.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ),0<x := self_mem_nhdsWithin
  constructor
  · intro d hd
    have hlim : Tendsto (deriv H) (𝓝[>] (0:ℝ)) (𝓝 (r*(H 0-d))) := by
      refine ((hH'.sub hd).const_mul r).congr' ?_
      exact hPos.mono fun x hx=>(hD x hx).symm
    constructor
    · intro h
      obtain ⟨x,hx,hxD⟩ := hB.mp h
      have hLT : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ),y<x := nhdsWithin_le_nhds (Iio_mem_nhds hx)
      have hh : ∀ᶠ y in 𝓝[>] (0:ℝ),deriv H y≤deriv H x := by
        filter_upwards [hLT,hPos] with y hy hpy
        exact hMono y hpy x hx hy.le
      have hNeg := (le_of_tendsto hlim hh).trans_lt hxD
      have Hh := neg_of_mul_neg_right hNeg hr.le
      linarith
    · intro hdH
      have hNeg : r*(H 0-d)<0 := mul_neg_of_pos_of_neg hr (sub_neg.mpr hdH)
      have ev : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ),deriv H x<0 := hlim.eventually (Iio_mem_nhds hNeg)
      obtain ⟨x,hx,hxD⟩ := (hPos.and ev).exists
      exact hB.mpr ⟨x,hx,hxD⟩
  · intro hG
    have hA : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), H x<H 0+1 :=
      hH'.eventually (Iio_mem_nhds (lt_add_one _))
    have hB' : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), H 0+1≤G x := hG.eventually_ge_atTop _
    obtain ⟨x,hx,Hx,Gx⟩ := (hPos.and (hA.and hB')).exists
    exact hB.mpr ⟨x,hx,by rw [hD x hx]; exact mul_neg_of_pos_of_neg hr (sub_neg.mpr (Hx.trans_le Gx))⟩
