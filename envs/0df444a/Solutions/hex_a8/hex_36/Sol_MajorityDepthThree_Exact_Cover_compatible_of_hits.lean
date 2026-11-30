-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.compatible_of_hits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:12.496452+00:00
-- url     : https://prove2.me/submissions/0026bd5e-321c-4b2d-bd2a-7afeccc8566b

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.ENGAAux

theorem enga_mem_transversals' {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (S : Finset α) : S ∈ transversals V F ↔ S ⊆ V ∧ ∀ c ∈ F, c.Holds S := by
  unfold transversals
  simp only [Finset.mem_filter, Finset.mem_powerset]

theorem enga_mem_residual' {α : Type} [DecidableEq α] {V : Finset α} (A : Family α)
    (ρ : Restriction V) (T : Finset α) :
    T ∈ residual A ρ ↔ ∃ S ∈ A, StronglyConsistent ρ S ∧ S \ ρ.pos = T := by
  unfold residual
  simp only [Finset.mem_image, Finset.mem_filter, and_assoc]

end MajorityDepthThree.Exact.ENGAAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.ENGAAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (ρ : Restriction V) (S : Finset α)
    (hS : S ∈ transversals V F) (hpos : ρ.pos ⊆ S)
    (hcl : ∀ c ∈ F, Disjoint c.1 ρ.pos → ∃ x ∈ c.1, x ∈ S ∧ x ∉ ρ.support)
    (hext : ∀ c ∈ ρ.extra, c.Holds (S \ ρ.support)) :
    Compatible (transversals V F) ρ S := by
  have hsupp : ρ.support = ρ.pos ∪ ρ.neg := rfl
  have hdis := ρ.disjoint
  rw [enga_mem_transversals'] at hS
  obtain ⟨hSV, _⟩ := hS
  have heq : (S \ ρ.neg) \ ρ.pos = S \ ρ.support := by
    ext x; simp only [Finset.mem_sdiff, hsupp, Finset.mem_union]; tauto
  have heq2 : (S \ ρ.neg) \ ρ.support = S \ ρ.support := by
    ext x; simp only [Finset.mem_sdiff, hsupp, Finset.mem_union]; tauto
  refine ⟨hpos, (enga_mem_residual' _ ρ _).mpr ⟨S \ ρ.neg, ?_, ⟨?_, ?_, ?_⟩, heq⟩⟩
  · rw [enga_mem_transversals']
    refine ⟨fun x hx => hSV (Finset.mem_sdiff.mp hx).1, ?_⟩
    intro c hc
    left
    by_cases h1 : Disjoint c.1 ρ.pos
    · obtain ⟨x, hx1, hxS, hxs⟩ := hcl c hc h1
      refine ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, ?_⟩, hx1⟩⟩
      intro hn; exact hxs (by rw [hsupp]; exact Finset.mem_union_right _ hn)
    · rw [Finset.not_disjoint_iff] at h1
      obtain ⟨x, hx1, hxp⟩ := h1
      exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpos hxp,
        fun hn => Finset.disjoint_left.mp hdis hxp hn⟩, hx1⟩⟩
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨hpos hx, fun hn => Finset.disjoint_left.mp hdis hx hn⟩
  · exact Finset.sdiff_disjoint
  · intro c hc; rw [heq2]; exact hext c hc
