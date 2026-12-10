-- Prove2me | solution 1 for Mata2024.Bridges.hasDerivFromSymmetricChords
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:59:09.711085+00:00
-- url     : https://prove2.me/submissions/e35d2a89-8e2d-43f3-9719-67c70ef63d59

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ→ℝ) (x d : ℝ)
    (h₁ : Tendsto (fun ε : ℝ => (f (x+ε)-f x)/ε) (𝓝[>]0) (𝓝 d))
    (h₂ : Tendsto (fun ε : ℝ => (f x-f (x-ε))/ε) (𝓝[>]0) (𝓝 d)) :
    HasDerivAt f d x := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  have hL : Tendsto (fun y : ℝ => x-y) (𝓝[<]x) (𝓝[>]0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h : Continuous (fun y : ℝ=>x-y) := continuous_const.sub continuous_id
      simpa only [sub_self] using (h.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a:=x) (s:=Iio x)] with y hy
      exact sub_pos.mpr (mem_Iio.mp hy)
  have hR : Tendsto (fun y : ℝ => y-x) (𝓝[>]x) (𝓝[>]0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h : Continuous (fun y : ℝ=>y-x) := continuous_id.sub continuous_const
      simpa only [sub_self] using (h.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a:=x) (s:=Ioi x)] with y hy
      exact sub_pos.mpr (mem_Ioi.mp hy)
  refine ⟨(h₂.comp hL).congr' (Eventually.of_forall (fun y => ?_)),
    (h₁.comp hR).congr' (Eventually.of_forall (fun y => ?_))⟩
  · rw [slope_def_field]
    change (f x-f (x-(x-y)))/(x-y)=(f y-f x)/(y-x)
    rw [sub_sub_cancel,← neg_sub x y,← neg_sub (f x) (f y),neg_div_neg_eq]
  · rw [slope_def_field]
    change (f (x+(y-x))-f x)/(y-x)=(f y-f x)/(y-x)
    rw [show x+(y-x)=y by ring]
