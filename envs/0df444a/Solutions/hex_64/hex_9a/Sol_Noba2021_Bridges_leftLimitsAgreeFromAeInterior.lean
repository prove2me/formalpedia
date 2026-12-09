-- Prove2me | solution 1 for Noba2021.Bridges.leftLimitsAgreeFromAeInterior
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:28:09.452855+00:00
-- url     : https://prove2.me/submissions/554a6e42-43a1-482c-b180-47fbb6f043c6

import Mathlib
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false

theorem solution (l a u v : ℝ) (hla : l<a) (f g : ℝ → ℝ)
    (hAE : f =ᵐ[volume.restrict (Ioo l a)] g)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) :
    u=v := by
  by_contra hne
  let ε := |u-v|/3
  have hε : 0<ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have he : ∀ᶠ x in 𝓝[<] a, dist (f x) u<ε ∧ dist (g x) v<ε :=
    ((Metric.tendsto_nhds.mp hf) _ hε).and ((Metric.tendsto_nhds.mp hg) _ hε)
  obtain ⟨S,hS,hGood⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hS
  let c := max l (a-δ/2)
  have hc : c<a := max_lt hla (by linarith)
  have hIn : Ioo c a ⊆ Ioo l a := fun x hx => ⟨(le_max_left ..).trans_lt hx.1,hx.2⟩
  have hν : volume (Ioo c a)≠0 := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hc)
  obtain ⟨x,hx,hxEq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hν
    (ae_mono (Measure.restrict_mono_set volume hIn) hAE)
  have hxS : x∈S := hBall (by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have H := (le_max_right l (a-δ/2)).trans_lt hx.1
    exact ⟨by linarith,by linarith [hx.2]⟩)
  have h := hGood ⟨hxS,hx.2⟩
  change dist (f x) u<ε ∧ dist (g x) v<ε at h
  rw [Real.dist_eq,Real.dist_eq,hxEq] at h
  have H := abs_sub_le u (g x) v
  rw [abs_sub_comm u (g x)] at H
  dsimp [ε] at h
  linarith [h.1,h.2,abs_nonneg (u-v)]
