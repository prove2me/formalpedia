-- Prove2me | solution 1 for TopologicalSpace.NoetherianSpace.mem_nhds_of_isConstructible_of_forall_isIrreducible
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:14.251162+00:00
-- url     : https://prove2.me/submissions/5d5374d5-14d2-4111-9d97-833d77b11685

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `TopologicalSpace.NoetherianSpace.mem_nhds_of_isConstructible_of_forall_isIrreducible`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open Topology TopologicalSpace

private lemma q16ot4_key {X : Type u} [TopologicalSpace X] {E : Set X} (hE : IsConstructible E)
    (Y : Set X) (hY : IsIrreducible Y) :
    (∃ U : Set X, IsOpen U ∧ (U ∩ Y).Nonempty ∧ U ∩ Y ⊆ E) ∨
      (∃ U : Set X, IsOpen U ∧ (U ∩ Y).Nonempty ∧ U ∩ Y ⊆ Eᶜ) := by
  induction hE using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases hUY : (U ∩ Y).Nonempty
    · exact Or.inl ⟨U, hU, hUY, Set.inter_subset_left⟩
    · refine Or.inr ⟨Set.univ, isOpen_univ, by simpa using hY.nonempty, ?_⟩
      rintro y ⟨-, hy⟩ hyU
      exact hUY ⟨y, hyU, hy⟩
  | union s _ t _ hs ht =>
    rcases hs with ⟨U, hU, hne, hsub⟩ | ⟨U₁, hU₁, hne₁, hsub₁⟩
    · exact Or.inl ⟨U, hU, hne, hsub.trans Set.subset_union_left⟩
    rcases ht with ⟨U, hU, hne, hsub⟩ | ⟨U₂, hU₂, hne₂, hsub₂⟩
    · exact Or.inl ⟨U, hU, hne, hsub.trans Set.subset_union_right⟩
    refine Or.inr ⟨U₁ ∩ U₂, hU₁.inter hU₂, ?_, ?_⟩
    · obtain ⟨y, hy⟩ := hY.2 U₁ U₂ hU₁ hU₂ (by rwa [Set.inter_comm]) (by rwa [Set.inter_comm])
      exact ⟨y, hy.2, hy.1⟩
    · rintro y ⟨⟨h1, h2⟩, hy⟩
      rw [Set.compl_union]
      exact ⟨hsub₁ ⟨h1, hy⟩, hsub₂ ⟨h2, hy⟩⟩
  | compl s _ hs =>
    rcases hs with hs | ⟨U, hU, hne, hsub⟩
    · exact Or.inr (by simpa only [compl_compl] using hs)
    · exact Or.inl ⟨U, hU, hne, hsub⟩

/-- When a constructible set is a neighbourhood -/
theorem _root_.solution
    {X : Type u} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] {E : Set X}
    (hE : Topology.IsConstructible E) (x : X)
    (h : ∀ Y : Set X, IsIrreducible Y → IsClosed Y → x ∈ Y → Y ⊆ closure (E ∩ Y)) :
    E ∈ nhds x := by
  have hdense_open : ∀ Y : Set X, IsIrreducible Y → IsClosed Y → x ∈ Y →
      ∃ V : Set X, IsOpen V ∧ (V ∩ Y).Nonempty ∧ V ∩ Y ⊆ E := by
    intro Y hY hYc hxY
    rcases q16ot4_key hE Y hY with hV | ⟨U, hU, ⟨y, hyU, hyY⟩, hsub⟩
    · exact hV
    · exfalso
      have hy := h Y hY hYc hxY hyY
      obtain ⟨z, hzU, hzE, hzY⟩ := mem_closure_iff.mp hy U hU hyU
      exact hsub ⟨hzU, hzY⟩ hzE
  suffices key : ∀ Y : Closeds X, x ∈ (Y : Set X) →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ (Y : Set X) ⊆ E by
    obtain ⟨U, hU, hxU, hsub⟩ := key ⊤ (by simp)
    exact Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy => hsub ⟨hy, by simp⟩)
  intro Y
  induction Y using WellFoundedLT.induction with
  | ind Y ih =>
  intro hxY
  have ih' : ∀ Y' : Set X, IsClosed Y' → Y' ⊂ (Y : Set X) → x ∈ Y' →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ Y' ⊆ E :=
    fun Y' hY' hlt hx => ih ⟨Y', hY'⟩ (SetLike.coe_ssubset_coe.mp hlt) hx
  by_cases hirr : IsIrreducible (Y : Set X)
  · obtain ⟨V, hV, ⟨v, hvV, hvY⟩, hVsub⟩ := hdense_open Y hirr Y.isClosed hxY
    by_cases hxV : x ∈ V
    · exact ⟨V, hV, hxV, hVsub⟩
    · obtain ⟨U, hU, hxU, hsub⟩ := ih' ((Y : Set X) \ V) (Y.isClosed.sdiff hV)
        ⟨Set.sdiff_subset, fun hc => (hc hvY).2 hvV⟩ ⟨hxY, hxV⟩
      refine ⟨U, hU, hxU, fun y hy => ?_⟩
      by_cases hyV : y ∈ V
      · exact hVsub ⟨hyV, hy.2⟩
      · exact hsub ⟨hy.1, hy.2, hyV⟩
  · have hpre : ¬ IsPreirreducible (Y : Set X) := fun hp => hirr ⟨⟨x, hxY⟩, hp⟩
    rw [isPreirreducible_iff_isClosed_union_isClosed] at hpre
    simp only [not_forall, not_or, exists_prop] at hpre
    obtain ⟨z₁, z₂, hz₁, hz₂, hcov, hn₁, hn₂⟩ := hpre
    have hlt₁ : (Y : Set X) ∩ z₁ ⊂ Y :=
      ⟨Set.inter_subset_left, fun hc => hn₁ (fun y hy => (hc hy).2)⟩
    have hlt₂ : (Y : Set X) ∩ z₂ ⊂ Y :=
      ⟨Set.inter_subset_left, fun hc => hn₂ (fun y hy => (hc hy).2)⟩
    by_cases hx₁ : x ∈ z₁ <;> by_cases hx₂ : x ∈ z₂
    · obtain ⟨U₁, hU₁, hxU₁, hs₁⟩ := ih' _ (Y.isClosed.inter hz₁) hlt₁ ⟨hxY, hx₁⟩
      obtain ⟨U₂, hU₂, hxU₂, hs₂⟩ := ih' _ (Y.isClosed.inter hz₂) hlt₂ ⟨hxY, hx₂⟩
      refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hxU₁, hxU₂⟩, fun y hy => ?_⟩
      rcases hcov hy.2 with hz | hz
      · exact hs₁ ⟨hy.1.1, hy.2, hz⟩
      · exact hs₂ ⟨hy.1.2, hy.2, hz⟩
    · obtain ⟨U₁, hU₁, hxU₁, hs₁⟩ := ih' _ (Y.isClosed.inter hz₁) hlt₁ ⟨hxY, hx₁⟩
      refine ⟨U₁ ∩ z₂ᶜ, hU₁.inter hz₂.isOpen_compl, ⟨hxU₁, hx₂⟩, fun y hy => ?_⟩
      exact hs₁ ⟨hy.1.1, hy.2, (hcov hy.2).resolve_right hy.1.2⟩
    · obtain ⟨U₂, hU₂, hxU₂, hs₂⟩ := ih' _ (Y.isClosed.inter hz₂) hlt₂ ⟨hxY, hx₂⟩
      refine ⟨U₂ ∩ z₁ᶜ, hU₂.inter hz₁.isOpen_compl, ⟨hxU₂, hx₁⟩, fun y hy => ?_⟩
      exact hs₂ ⟨hy.1.1, hy.2, (hcov hy.2).resolve_left hy.1.2⟩
    · exact ((hcov hxY).elim hx₁ hx₂).elim

end
