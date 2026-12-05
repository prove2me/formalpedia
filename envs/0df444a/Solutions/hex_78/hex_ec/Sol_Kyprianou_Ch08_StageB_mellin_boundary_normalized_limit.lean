-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.mellin_boundary_normalized_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:27:53.030508+00:00
-- url     : https://prove2.me/submissions/44b1e253-7f01-416e-93e6-825d7533d994

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Theorems.hex_76.hex_a7.Thm_Kyprianou_Ch08_StageB_mellin_boundary_split_bounds

open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem solution (G : ℝ → ℝ) (hG : Measurable G)
    (hGn : ∀ u : ℝ, 0 < u → 0 ≤ G u)
    (hG₀ : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 1))
    (ν₀ : ℝ) (hν₀ : 0 < ν₀)
    (hI : IntegrableOn (fun u : ℝ => G u * u ^ (ν₀ - 1)) (Ioi 0)) :
    (∀ᶠ ν : ℝ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun u : ℝ => G u * u ^ (ν - 1)) (Ioi 0)) ∧
    Tendsto (fun ν : ℝ => ν * (∫ u in Ioi (0 : ℝ), G u * u ^ (ν - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let H := fun ν : ℝ => ∫ u in Ioi (0 : ℝ), G u * u ^ (ν - 1)
  have hνs : ∀ᶠ ν : ℝ in 𝓝[>] (0 : ℝ), ν ∈ Ioc (0 : ℝ) ν₀ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨ν₀,hν₀,subset_rfl⟩
  have hprep (ε : ℝ) (he : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ ν : ℝ in 𝓝[>] (0 : ℝ),
          IntegrableOn (fun u : ℝ => G u * u ^ (ν - 1)) (Ioi 0) ∧
          (1-ε) * δ^ν ≤ ν * H ν ∧
          ν * H ν ≤ (1+ε) * δ^ν +
            ν * (δ^(-ν₀) * ∫ u in Ioi δ, G u * u ^ (ν₀-1)) := by
    have hLower := (tendsto_order.1 hG₀).1 (1-ε) (by linarith)
    have hUpper := (tendsto_order.1 hG₀).2 (1+ε) (by linarith)
    obtain ⟨s, hs, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hLower.and hUpper)
    let δ := min s 1
    have hδ : 0 < δ := lt_min hs zero_lt_one
    have hδ₁ : δ ≤ 1 := min_le_right _ _
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hνs] with ν hν
    exact Kyprianou.Ch08.StageB.mellin_boundary_split_bounds G hG hGn δ ε ν ν₀ hδ hδ₁ hν.1 hν.2 hI
      (fun u hu => let hbu := hb ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
        ⟨hbu.1.le,hbu.2.le⟩)
  have hp (δ : ℝ) (hd : 0 < δ) :
      Tendsto (fun ν : ℝ => δ ^ ν) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : ContinuousAt (fun ν : ℝ => δ ^ ν) 0 := Real.continuousAt_const_rpow hd.ne'
    simpa only [Real.rpow_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hi : Tendsto (fun ν : ℝ => ν) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨?_,tendsto_order.2 ⟨?_,?_⟩⟩
  · obtain ⟨_,_,hD⟩ := hprep 1 zero_lt_one
    exact hD.mono fun ν hν => hν.1
  · intro a ha
    let ε := (1-a)/2
    have he : 0 < ε := by dsimp [ε]; linarith
    have hgap : a < 1 - ε := by dsimp [ε]; linarith
    obtain ⟨δ,hδ,hD⟩ := hprep ε he
    have hl : Tendsto (fun ν : ℝ => (1-ε)*δ^ν) (𝓝[>] (0 : ℝ)) (𝓝 (1-ε)) := by
      simpa only [mul_one] using tendsto_const_nhds.mul (hp δ hδ)
    filter_upwards [hD,(tendsto_order.1 hl).1 a hgap] with ν hν hν'
    exact hν'.trans_le hν.2.1
  · intro a ha
    let ε := (a-1)/2
    have he : 0 < ε := by dsimp [ε]; linarith
    have hgap : 1 + ε < a := by dsimp [ε]; linarith
    obtain ⟨δ,hδ,hD⟩ := hprep ε he
    let C := δ^(-ν₀) * ∫ u in Ioi δ, G u * u^(ν₀-1)
    have hu : Tendsto (fun ν : ℝ => (1+ε)*δ^ν + ν*C) (𝓝[>] (0 : ℝ)) (𝓝 (1+ε)) := by
      simpa only [mul_one,zero_mul,add_zero] using
        (tendsto_const_nhds.mul (hp δ hδ)).add (hi.mul tendsto_const_nhds)
    filter_upwards [hD,(tendsto_order.1 hu).2 a hgap] with ν hν hν'
    exact hν.2.2.trans_lt hν'
