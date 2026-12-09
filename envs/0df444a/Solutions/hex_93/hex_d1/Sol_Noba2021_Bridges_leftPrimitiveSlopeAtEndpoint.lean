-- Prove2me | solution 1 for Noba2021.Bridges.leftPrimitiveSlopeAtEndpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:10:20.026431+00:00
-- url     : https://prove2.me/submissions/d2be379a-2cff-4bbb-8ab8-c2b362a7616d

import Theorems.hex_38.hex_00.Thm_Noba2021_Bridges_rightPrimitiveSlopeAtZero
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (w d : ℝ → ℝ) (a c : ℝ) (ha : 0<a)
    (hI : ∀ x∈Ioo 0 a, IntervalIntegrable d volume x a)
    (hP : ∀ x∈Ioo 0 a, w a-w x=∫ z in x..a,d z)
    (hd : Tendsto d (𝓝[<] a) (𝓝 c)) :
    Tendsto (fun x : ℝ => (w a-w x)/(a-x)) (𝓝[<] a) (𝓝 c) := by
  let f (z : ℝ) := w a-w (a-z)
  let g (z : ℝ) := d (a-z)
  have he : Tendsto (fun z : ℝ => a-z) (𝓝[>] (0:ℝ)) (𝓝[<] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    have H : ContinuousAt (fun z : ℝ => a-z) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    refine ⟨by simpa only [sub_zero] using (H.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))),?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact show a-z<a from sub_lt_self _ (show 0<z from hz)
  have hf (x : ℝ) (hx : x∈Ioo 0 a) : a-x∈Ioo 0 a := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
  have H := Noba2021.Bridges.rightPrimitiveSlopeAtZero f g a c ha
    (fun z hz => by
      have hh := (hI (a-z) (hf z hz)).comp_sub_left a
      simpa only [g,sub_self,sub_sub_cancel] using hh.symm)
    (fun z hz => by
      have H := hP (a-z) (hf z hz)
      unfold f g
      rw [sub_zero,sub_self,sub_zero,intervalIntegral.integral_comp_sub_left,sub_zero]
      exact H)
    (hd.comp he)
  have hs : Tendsto (fun z : ℝ => a-z) (𝓝[<] a) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have H : ContinuousAt (fun z : ℝ => a-z) a :=
      (continuous_const.sub continuous_id).continuousAt
    refine ⟨by simpa only [sub_self] using (H.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio a))),?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact show 0<a-z from sub_pos.mpr (show z<a from hz)
  simpa only [f,Function.comp_def,sub_zero,sub_self,sub_sub_cancel] using H.comp hs
