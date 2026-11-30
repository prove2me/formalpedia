-- Prove2me | solution 1 for overlap_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:27:02.616645+00:00
-- url     : https://prove2.me/submissions/f27fd360-a95a-4f56-b596-83c936a321fa

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Theorems.hex_73.hex_e2.Thm_tendsto_top_of_strictAntiOn_image
import Theorems.hex_c6.hex_cd.Thm_strictMonoOn_or_strictAntiOn_of_injOn_Ioo


set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]
theorem _root_.solution [T2Space M] (a b : OpenPartialHomeomorph M NNReal)
    {p r q w : NNReal}
    (ha : a '' (a.source ∩ b.source) = Ioo p r)
    (hb : b '' (a.source ∩ b.source) = Ioo q w)
    (hr : r ∈ a.target) (hq : q ∈ b.target) :
    ∀ x ∈ a.source ∩ b.source, ∀ y ∈ a.source ∩ b.source,
      a x < a y → b x < b y := by
  set S := a.source ∩ b.source with hSdef
  have hSa : S ⊆ a.source := inter_subset_left
  have hSb : S ⊆ b.source := inter_subset_right
  have hacoord : ∀ x ∈ S, a x ∈ Ioo p r := fun x hx => ha ▸ mem_image_of_mem a hx
  by_cases hpr : p < r
  swap
  · intro x hx y hy hxy
    exact absurd ((hacoord x hx).1.trans (hacoord x hx).2) hpr
  set τ : NNReal → NNReal := fun t => b (a.symm t) with hτdef
  have hsymm : ∀ t ∈ Ioo p r, a.symm t ∈ S ∧ a (a.symm t) = t := by
    intro t ht
    rw [← ha] at ht
    obtain ⟨x, hxS, rfl⟩ := ht
    rw [a.left_inv (hSa hxS)]
    exact ⟨hxS, rfl⟩
  have hkey : ∀ x ∈ S, τ (a x) = b x := by
    intro x hx
    simp only [hτdef]
    rw [a.left_inv (hSa hx)]
  have hτmaps : ∀ t ∈ Ioo p r, τ t ∈ Ioo q w := by
    intro t ht
    have hb' : b (a.symm t) ∈ b '' S := mem_image_of_mem b (hsymm t ht).1
    exact hb ▸ hb'
  have hIoo_target : Ioo p r ⊆ a.target := by
    rw [← ha]
    rintro y ⟨z, hz, rfl⟩
    exact a.map_source (hSa hz)
  have hqw_target : Ioo q w ⊆ b.target := by
    rw [← hb]
    rintro y ⟨z, hz, rfl⟩
    exact b.map_source (hSb hz)
  have hcont : ContinuousOn τ (Ioo p r) :=
    b.continuousOn.comp (a.symm.continuousOn.mono hIoo_target)
      (fun t ht => hSb (hsymm t ht).1)
  have hinj : InjOn τ (Ioo p r) := by
    intro t1 ht1 t2 ht2 heq
    obtain ⟨h1S, h1e⟩ := hsymm t1 ht1
    obtain ⟨h2S, h2e⟩ := hsymm t2 ht2
    have h12 : a.symm t1 = a.symm t2 := b.injOn (hSb h1S) (hSb h2S) heq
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
        obtain ⟨x, hxS, rfl⟩ := hy
        exact ⟨a x, hacoord x hxS, hkey x hxS⟩
    have hτlim : Tendsto τ (𝓝[<] r) (𝓝 q) :=
      tendsto_top_of_strictAntiOn_image hpr hanti himg
    have hF : 𝓝[Ioo p r] r = 𝓝[<] r := nhdsWithin_Ioo_eq_nhdsLT hpr
    have hFne : (𝓝[Ioo p r] r).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      rw [closure_Ioo hpr.ne]
      exact ⟨hpr.le, le_refl r⟩
    have hlim1 : Tendsto a.symm (𝓝[Ioo p r] r) (𝓝 (a.symm r)) :=
      (a.symm.continuousOn r hr).mono hIoo_target
    have hτq : Tendsto τ (𝓝[Ioo p r] r) (𝓝 q) := hF ▸ hτlim
    have hτq' : Tendsto τ (𝓝[Ioo p r] r) (𝓝[b.target] q) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hτq, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hqw_target (hτmaps t ht)
    have hlim2 : Tendsto (b.symm ∘ τ) (𝓝[Ioo p r] r) (𝓝 (b.symm q)) :=
      Tendsto.comp (b.symm.continuousOn q hq) hτq'
    have hlim2' : Tendsto a.symm (𝓝[Ioo p r] r) (𝓝 (b.symm q)) := by
      apply Tendsto.congr' _ hlim2
      filter_upwards [self_mem_nhdsWithin] with t ht
      show b.symm (τ t) = a.symm t
      simp only [hτdef]
      exact b.left_inv (hSb (hsymm t ht).1)
    have hz : a.symm r = b.symm q := tendsto_nhds_unique' hFne hlim1 hlim2'
    have hzS : a.symm r ∈ S := by
      refine ⟨a.map_target hr, ?_⟩
      rw [hz]
      exact b.map_target hq
    have hr' : a (a.symm r) ∈ Ioo p r := hacoord _ hzS
    rw [a.right_inv hr] at hr'
    exact lt_irrefl r hr'.2
