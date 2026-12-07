-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_left_clock_preserves_path_left_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:48:47.005096+00:00
-- url     : https://prove2.me/submissions/3cbd330d-0b5f-456d-b2ba-0f2c9beb2a41

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Monotone

open Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (θ : Time → Mass) (hm : Monotone θ) (t : Time) (ht : 0 < t)
    (b : Mass) (hb : b ≠ ⊤) (hSup : b = sSup (θ '' Iio t))
    (X XL : Time → ℝ)
    (hX : ∀ a : Time, 0 < a → Tendsto X (𝓝[Iio a] a) (𝓝 (XL a))) :
    ∃ l : ℝ, Tendsto (fun s : Time => X (θ s).toNNReal) (𝓝[Iio t] t) (𝓝 l) := by
  have hbB (s : Time) (hs : s < t) : θ s ≤ b := by
    rw [hSup]
    exact le_sSup (mem_image_of_mem θ hs)
  have hθ : Tendsto θ (𝓝[Iio t] t) (𝓝 b) := hSup ▸ hm.tendsto_nhdsLT t
  have hIn : ∀ᶠ s in 𝓝[Iio t] t, s < t := self_mem_nhdsWithin
  by_cases h : ∃ s < t, θ s = b
  · obtain ⟨s,hs,he⟩ := h
    refine ⟨X b.toNNReal,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hs] with v hv
    have H : θ v = b := le_antisymm (hbB v hv.2) (he ▸ hm hv.1.le)
    rw [H]
  · have hlt (s : Time) (hs : s < t) : θ s < b :=
      lt_of_le_of_ne (hbB s hs) fun e => h ⟨s,hs,e⟩
    have hPos : 0 < b.toNNReal := by
      have hh := hlt 0 ht
      apply lt_of_le_of_lt (zero_le : (0 : Time) ≤ (θ 0).toNNReal)
      exact (ENNReal.toNNReal_lt_toNNReal (ne_top_of_lt hh) hb).mpr hh
    have hLim : Tendsto (fun s : Time => (θ s).toNNReal) (𝓝[Iio t] t)
        (𝓝[Iio b.toNNReal] b.toNNReal) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(ENNReal.tendsto_toNNReal hb).comp hθ,?_⟩
      filter_upwards [hIn] with s hs
      have hh := hlt s hs
      exact (ENNReal.toNNReal_lt_toNNReal (ne_top_of_lt hh) hb).mpr hh
    exact ⟨XL b.toNNReal,(hX _ hPos).comp hLim⟩
