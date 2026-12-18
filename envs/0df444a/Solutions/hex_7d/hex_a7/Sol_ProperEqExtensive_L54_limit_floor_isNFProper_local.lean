-- Prove2me | solution 1 for ProperEqExtensive.L54.limit_floor_isNFProper_local
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:21:11.525832+00:00
-- url     : https://prove2.me/submissions/ed9c1009-26b7-4ed2-be15-0b6f7c1a16b9

import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2

open Filter Topology ProperEqExtensive

theorem lfl_floor (Γ : EFG) (ε : ℝ) (hε : 0 < ε) (x : Γ.Profile)
    (h : Γ.IsEpsSeqProperEqFloor ε x) : Γ.IsEpsSeqProperEq ε x := by
  intro i
  obtain ⟨h1, h2, h3⟩ := h i
  exact ⟨h1, fun σ => lt_of_lt_of_le (by positivity) (h2 σ), h3⟩

theorem lfl_main (Γ : EFG) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (f : ℝ → Γ.Profile)
    (hf : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → Γ.IsEpsSeqProperEqFloor ε (f ε)) (xs : Γ.Profile)
    (hxs : MapClusterPt xs (𝓝[>] (0 : ℝ)) f) : Γ.IsNFProperEqPoint xs := by
  rw [← (theorem_4_2.2 Γ xs)]
  have hne : (𝓝[>] (0 : ℝ) ⊓ comap f (𝓝 xs)).NeBot := by
    have := hxs.neBot
    rw [inf_comm] at this
    exact (map_neBot_iff f).1 (by rw [Filter.push_pull]; exact this)
  obtain ⟨e, he⟩ := Filter.exists_seq_tendsto (𝓝[>] (0 : ℝ) ⊓ comap f (𝓝 xs))
  have he1 : Tendsto e atTop (𝓝[>] (0 : ℝ)) := he.mono_right inf_le_left
  have he2 : Tendsto (f ∘ e) atTop (𝓝 xs) := tendsto_comap_iff.1 (he.mono_right inf_le_right)
  have hev : ∀ᶠ n in atTop, 0 < e n ∧ e n ≤ ε₀ := by
    have h1 : ∀ᶠ n in atTop, e n ∈ Set.Ioo (0 : ℝ) ε₀ :=
      he1 (Ioo_mem_nhdsGT hε₀)
    filter_upwards [h1] with n hn using ⟨hn.1, hn.2.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨fun n => f (e (n + N)), fun n => e (n + N), fun n => (hN _ (by omega)).1, ?_, ?_, ?_⟩
  · exact (tendsto_nhds_of_tendsto_nhdsWithin he1).comp (tendsto_add_atTop_nat N)
  · exact he2.comp (tendsto_add_atTop_nat N)
  · intro n
    exact lfl_floor Γ _ (hN _ (by omega)).1 _ (hf _ (hN _ (by omega)).1 (hN _ (by omega)).2)

theorem solution (Γ : EFG) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (f : ℝ → Γ.Profile) (hf : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → Γ.IsEpsSeqProperEqFloor ε (f ε)) (xs : Γ.Profile) (hxs : MapClusterPt xs (𝓝[>] (0 : ℝ)) f) : Γ.IsNFProperEqPoint xs :=
  lfl_main Γ ε₀ hε₀ f hf xs hxs
