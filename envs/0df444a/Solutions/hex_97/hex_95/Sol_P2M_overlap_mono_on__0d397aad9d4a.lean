-- Prove2me | solution 1 for P2M_overlap_mono_on__0d397aad9d4a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:28:36.399583+00:00
-- url     : https://prove2.me/submissions/a93b68e0-98af-48c9-bd68-b31fadc65b76

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Definitions.hex_b8.hex_c8.Def_OneMfld_TwoComponents
import Theorems.hex_2a.hex_81.Thm_tendsto_bot_of_strictAntiOn_image
import Theorems.hex_c6.hex_cd.Thm_strictMonoOn_or_strictAntiOn_of_injOn_Ioo


set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]
theorem _root_.solution [T2Space M] (a b : OpenPartialHomeomorph M NNReal)
    {W : Set M} (hW : W ⊆ a.source ∩ b.source)
    {p r q w : NNReal}
    (ha : a '' W = Ioo p r)
    (hb : b '' W = Ioo q w)
    (hp : p ∈ a.target) (hw : w ∈ b.target)
    (hpS : p ∉ a '' (a.source ∩ b.source)) :
    ∀ x ∈ W, ∀ y ∈ W, a x < a y → b x < b y := by
  have hWa : W ⊆ a.source := hW.trans inter_subset_left
  have hWb : W ⊆ b.source := hW.trans inter_subset_right
  have hacoord : ∀ x ∈ W, a x ∈ Ioo p r := fun x hx => ha ▸ mem_image_of_mem a hx
  by_cases hpr : p < r
  swap
  · intro x hx y hy hxy
    exact absurd ((hacoord x hx).1.trans (hacoord x hx).2) hpr
  set τ : NNReal → NNReal := fun t => b (a.symm t) with hτdef
  have hsymm : ∀ t ∈ Ioo p r, a.symm t ∈ W ∧ a (a.symm t) = t := by
    intro t ht
    rw [← ha] at ht
    obtain ⟨x, hxW, rfl⟩ := ht
    rw [a.left_inv (hWa hxW)]
    exact ⟨hxW, rfl⟩
  have hkey : ∀ x ∈ W, τ (a x) = b x := by
    intro x hx
    simp only [hτdef]
    rw [a.left_inv (hWa hx)]
  have hτmaps : ∀ t ∈ Ioo p r, τ t ∈ Ioo q w := by
    intro t ht
    have hb' : b (a.symm t) ∈ b '' W := mem_image_of_mem b (hsymm t ht).1
    exact hb ▸ hb'
  have hIoo_target : Ioo p r ⊆ a.target := by
    rw [← ha]
    rintro y ⟨z, hz, rfl⟩
    exact a.map_source (hWa hz)
  have hqw_target : Ioo q w ⊆ b.target := by
    rw [← hb]
    rintro y ⟨z, hz, rfl⟩
    exact b.map_source (hWb hz)
  have hcont : ContinuousOn τ (Ioo p r) :=
    b.continuousOn.comp (a.symm.continuousOn.mono hIoo_target)
      (fun t ht => hWb (hsymm t ht).1)
  have hinj : InjOn τ (Ioo p r) := by
    intro t1 ht1 t2 ht2 heq
    obtain ⟨h1W, h1e⟩ := hsymm t1 ht1
    obtain ⟨h2W, h2e⟩ := hsymm t2 ht2
    have h12 : a.symm t1 = a.symm t2 := b.injOn (hWb h1W) (hWb h2W) heq
    rw [← h1e, ← h2e, h12]
  rcases strictMonoOn_or_strictAntiOn_of_injOn_Ioo hcont hinj with hmono | hanti
  · intro x hx y hy hxy
    have h := hmono (hacoord x hx) (hacoord y hy) hxy
    rwa [hkey x hx, hkey y hy] at h
  · exfalso
    have himg : τ '' Ioo p r = Ioo q w := by
      apply subset_antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact hτmaps t ht
      · intro y hy
        rw [← hb] at hy
        obtain ⟨x, hxW, rfl⟩ := hy
        exact ⟨a x, hacoord x hxW, hkey x hxW⟩
    have hτlim : Tendsto τ (𝓝[>] p) (𝓝 w) :=
      tendsto_bot_of_strictAntiOn_image hpr hanti himg
    have hF : 𝓝[Ioo p r] p = 𝓝[>] p := nhdsWithin_Ioo_eq_nhdsGT hpr
    have hFne : (𝓝[Ioo p r] p).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      rw [closure_Ioo hpr.ne]
      exact ⟨le_refl p, hpr.le⟩
    have hlim1 : Tendsto a.symm (𝓝[Ioo p r] p) (𝓝 (a.symm p)) :=
      (a.symm.continuousOn p hp).mono hIoo_target
    have hτw : Tendsto τ (𝓝[Ioo p r] p) (𝓝 w) := hF ▸ hτlim
    have hτw' : Tendsto τ (𝓝[Ioo p r] p) (𝓝[b.target] w) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hτw, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hqw_target (hτmaps t ht)
    have hlim2 : Tendsto (b.symm ∘ τ) (𝓝[Ioo p r] p) (𝓝 (b.symm w)) :=
      Tendsto.comp (b.symm.continuousOn w hw) hτw'
    have hlim2' : Tendsto a.symm (𝓝[Ioo p r] p) (𝓝 (b.symm w)) := by
      apply Tendsto.congr' _ hlim2
      filter_upwards [self_mem_nhdsWithin] with t ht
      show b.symm (τ t) = a.symm t
      simp only [hτdef]
      exact b.left_inv (hWb (hsymm t ht).1)
    have hz : a.symm p = b.symm w := tendsto_nhds_unique' hFne hlim1 hlim2'
    have hzS : a.symm p ∈ a.source ∩ b.source := by
      refine ⟨a.map_target hp, ?_⟩
      rw [hz]
      exact b.map_target hw
    exact hpS ⟨a.symm p, hzS, a.right_inv hp⟩
