-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.residual_transversals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:12.506023+00:00
-- url     : https://prove2.me/submissions/4c6f362c-c34d-498b-aae5-5d3bdc8c10f8

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.ENGAAux

theorem enga_mem_transversals {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (S : Finset α) : S ∈ transversals V F ↔ S ⊆ V ∧ ∀ c ∈ F, c.Holds S := by
  unfold transversals
  simp only [Finset.mem_filter, Finset.mem_powerset]

theorem enga_mem_residual {α : Type} [DecidableEq α] {V : Finset α} (A : Family α)
    (ρ : Restriction V) (T : Finset α) :
    T ∈ residual A ρ ↔ ∃ S ∈ A, StronglyConsistent ρ S ∧ S \ ρ.pos = T := by
  unfold residual
  simp only [Finset.mem_image, Finset.mem_filter, and_assoc]

theorem enga_mem_restrictCNF {α : Type} [DecidableEq α] {V : Finset α} (F : CNF α)
    (ρ : Restriction V) (d : Clause α) :
    d ∈ restrictCNF F ρ ↔ (∃ c ∈ F, (Disjoint c.1 ρ.pos ∧ Disjoint c.2 ρ.neg) ∧
      (c.1 \ ρ.support, c.2 \ ρ.support) = d) ∨ d ∈ ρ.extra := by
  unfold restrictCNF
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem enga_residual_transversals {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (ρ : Restriction V) :
    residual (transversals V F) ρ = transversals (V \ ρ.support) (restrictCNF F ρ) := by
  have hsupp : ρ.support = ρ.pos ∪ ρ.neg := rfl
  have hdis := ρ.disjoint
  ext T
  rw [enga_mem_residual, enga_mem_transversals]
  constructor
  · rintro ⟨S, hS, ⟨hpos, hneg, hext⟩, rfl⟩
    rw [enga_mem_transversals] at hS
    obtain ⟨hSV, hcl⟩ := hS
    have hT : S \ ρ.pos = S \ ρ.support := by
      ext x
      simp only [Finset.mem_sdiff, hsupp, Finset.mem_union]
      constructor
      · rintro ⟨hx, hxp⟩
        exact ⟨hx, fun h => h.elim hxp (fun hn => Finset.disjoint_left.mp hneg hx hn)⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, fun hp => h (Or.inl hp)⟩
    refine ⟨?_, ?_⟩
    · rw [hT]; exact Finset.sdiff_subset_sdiff hSV le_rfl
    · intro d hd
      rw [enga_mem_restrictCNF] at hd
      rcases hd with ⟨c, hc, ⟨hc1, hc2⟩, rfl⟩ | hd
      · rcases hcl c hc with ⟨x, hx⟩ | ⟨x, hx⟩
        · rw [Finset.mem_inter] at hx
          left
          refine ⟨x, ?_⟩
          rw [hT]
          simp only [Finset.mem_inter, Finset.mem_sdiff, hsupp, Finset.mem_union]
          have hxp : x ∉ ρ.pos := Finset.disjoint_left.mp hc1 hx.2
          have hxn : x ∉ ρ.neg := Finset.disjoint_left.mp hneg hx.1
          exact ⟨⟨hx.1, by tauto⟩, hx.2, by tauto⟩
        · rw [Finset.mem_sdiff] at hx
          right
          refine ⟨x, ?_⟩
          simp only [Finset.mem_sdiff, hsupp, Finset.mem_union]
          have hxn : x ∉ ρ.neg := Finset.disjoint_left.mp hc2 hx.1
          have hxp : x ∉ ρ.pos := fun h => hx.2 (hpos h)
          exact ⟨⟨hx.1, by tauto⟩, fun h => hx.2 h.1⟩
      · rw [hT]; exact hext d hd
  · rintro ⟨hTV, hcl⟩
    have hTp : Disjoint T ρ.pos := by
      rw [Finset.disjoint_left]; intro x hx hp
      have := (Finset.mem_sdiff.mp (hTV hx)).2
      exact this (by rw [hsupp]; exact Finset.mem_union_left _ hp)
    have hTn : Disjoint T ρ.neg := by
      rw [Finset.disjoint_left]; intro x hx hn
      have := (Finset.mem_sdiff.mp (hTV hx)).2
      exact this (by rw [hsupp]; exact Finset.mem_union_right _ hn)
    have hTsupp : (T ∪ ρ.pos) \ ρ.support = T := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, hsupp]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd (Or.inl h1) h2
      · intro hx
        refine ⟨Or.inl hx, ?_⟩
        rintro (h | h)
        · exact Finset.disjoint_left.mp hTp hx h
        · exact Finset.disjoint_left.mp hTn hx h
    refine ⟨T ∪ ρ.pos, ?_, ⟨Finset.subset_union_right, ?_, ?_⟩, ?_⟩
    · rw [enga_mem_transversals]
      refine ⟨Finset.union_subset (fun x hx => (Finset.mem_sdiff.mp (hTV hx)).1) ρ.pos_sub, ?_⟩
      intro c hc
      by_cases h1 : Disjoint c.1 ρ.pos
      · by_cases h2 : Disjoint c.2 ρ.neg
        · have hd := hcl (c.1 \ ρ.support, c.2 \ ρ.support)
            ((enga_mem_restrictCNF F ρ _).mpr (Or.inl ⟨c, hc, ⟨h1, h2⟩, rfl⟩))
          rcases hd with ⟨x, hx⟩ | ⟨x, hx⟩
          · left; refine ⟨x, ?_⟩
            simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hx ⊢
            exact ⟨Or.inl hx.1, hx.2.1⟩
          · right; refine ⟨x, ?_⟩
            simp only [Finset.mem_sdiff, Finset.mem_union, hsupp] at hx ⊢
            exact ⟨hx.1.1, fun h => h.elim hx.2 (fun hp => hx.1.2 (Or.inl hp))⟩
        · rw [Finset.not_disjoint_iff] at h2
          obtain ⟨x, hx2, hxn⟩ := h2
          right; refine ⟨x, ?_⟩
          simp only [Finset.mem_sdiff, Finset.mem_union]
          refine ⟨hx2, ?_⟩
          rintro (h | h)
          · exact Finset.disjoint_left.mp hTn h hxn
          · exact Finset.disjoint_left.mp hdis h hxn
      · rw [Finset.not_disjoint_iff] at h1
        obtain ⟨x, hx1, hxp⟩ := h1
        left; exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxp, hx1⟩⟩
    · exact Finset.disjoint_union_left.mpr ⟨hTn, hdis⟩
    · intro c hc; rw [hTsupp]
      exact hcl c ((enga_mem_restrictCNF F ρ _).mpr (Or.inr hc))
    · rw [Finset.union_sdiff_right]
      exact Finset.sdiff_eq_self_of_disjoint hTp

end MajorityDepthThree.Exact.ENGAAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.ENGAAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (_hv : ValidCNF V F) (ρ : Restriction V) :
    residual (transversals V F) ρ = transversals (V \ ρ.support) (restrictCNF F ρ) :=
  enga_residual_transversals V F ρ
