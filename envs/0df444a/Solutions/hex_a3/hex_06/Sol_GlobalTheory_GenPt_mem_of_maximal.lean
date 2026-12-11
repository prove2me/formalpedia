-- Prove2me | solution 1 for GlobalTheory.GenPt.mem_of_maximal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:30:33.896816+00:00
-- url     : https://prove2.me/submissions/b4c097da-40de-4d22-80c3-59a61b72cd31

import Mathlib
open AlgebraicGeometry TopologicalSpace Topology

lemma aux {α : Type*} [TopologicalSpace α] [NoetherianSpace α] [QuasiSober α]
    (S : Set α) (hS : IsOpen S) (p : α) (hp : p ∈ closure S) : ∃ s ∈ S, s ⤳ p := by
  haveI : NoetherianSpace S := NoetherianSpace.set S
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := S)
  have hcov : (⋃₀ irreducibleComponents S : Set S) = Set.univ := sUnion_irreducibleComponents (X := S)
  have hS' : S = ⋃ Z ∈ irreducibleComponents S, ((↑) : S → α) '' Z := by
    ext x; constructor
    · intro hx
      have : (⟨x, hx⟩ : S) ∈ (⋃₀ irreducibleComponents S : Set S) := by rw [hcov]; trivial
      obtain ⟨Z, hZ, hxZ⟩ := this
      simp only [Set.mem_iUnion]
      exact ⟨Z, hZ, ⟨x, hx⟩, hxZ, rfl⟩
    · intro hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨Z, _, y, _, rfl⟩ := hx
      exact y.2
  have hcl : closure S = ⋃ Z ∈ irreducibleComponents S, closure (((↑) : S → α) '' Z) := by
    conv_lhs => rw [hS']
    exact (hfin.closure_biUnion _)
  rw [hcl] at hp
  simp only [Set.mem_iUnion] at hp
  obtain ⟨Z, hZ, hpZ⟩ := hp
  have hirr : IsIrreducible Z := hZ.1  
  have hirr' : IsIrreducible (closure (((↑) : S → α) '' Z)) :=
    (hirr.image _ continuous_subtype_val.continuousOn).closure
  obtain ⟨g, hg⟩ := QuasiSober.sober hirr' isClosed_closure
  have hne : (closure (((↑) : S → α) '' Z) ∩ S).Nonempty := by
    obtain ⟨z, hz⟩ := hirr.nonempty
    exact ⟨z, subset_closure ⟨z, hz, rfl⟩, z.2⟩
  have hgS : g ∈ S := (hg.mem_open_set_iff hS).mpr hne
  refine ⟨g, hgS, ?_⟩
  rw [specializes_iff_mem_closure, hg.def]
  exact hpZ

theorem solution {X : Scheme.{0}} [IsLocallyNoetherian X] (p : X)
    (hp : ∀ q : X, q ⤳ p → q = p) (O : Set X) (hO : IsOpen O) (hd : Dense O) : p ∈ O := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hpV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
  haveI : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hN : NoetherianSpace ↥(V : Set X) := noetherianSpace_of_isAffineOpen V hV
  have hemb : IsOpenEmbedding (Subtype.val : ↥(V : Set X) → X) := V.isOpenEmbedding'
  haveI : QuasiSober ↥(V : Set X) := hemb.quasiSober
  set S : Set ↥(V : Set X) := Subtype.val ⁻¹' O with hSdef
  have hSo : IsOpen S := hO.preimage continuous_subtype_val
  have hpcl : (⟨p, hpV⟩ : ↥(V : Set X)) ∈ closure S := by
    have hc := hemb.isInducing.closure_eq_preimage_closure_image S
    rw [hc]
    have himg : (Subtype.val : ↥(V : Set X) → X) '' S = O ∩ V := by
      rw [hSdef, Set.image_preimage_eq_inter_range]; simp
    rw [Set.mem_preimage, himg]
    have hcl : (V : Set X) ⊆ closure (O ∩ (V : Set X)) := by
      intro x hx
      rw [mem_closure_iff]
      intro W hW hxW
      obtain ⟨y, hyWV, hyO⟩ := hd.inter_open_nonempty (W ∩ V) (hW.inter V.isOpen) ⟨x, hxW, hx⟩
      exact ⟨y, hyWV.1, hyO, hyWV.2⟩
    exact hcl hpV
  obtain ⟨s, hsS, hsp⟩ := aux S hSo _ hpcl
  have h1 : ((s : ↥(V : Set X)) : X) ⤳ p := hsp.map continuous_subtype_val
  have := hp _ h1
  exact this ▸ hsS
