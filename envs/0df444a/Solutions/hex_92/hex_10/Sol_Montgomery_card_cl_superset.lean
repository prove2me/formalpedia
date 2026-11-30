-- Prove2me | solution 1 for Montgomery.card_cl_superset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:15:19.069961+00:00
-- url     : https://prove2.me/submissions/2f1e9085-e9dd-4efe-a38b-8e119b3b19ca

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_49.hex_69.Thm_Montgomery_mem_cl_iff
public import Theorems.hex_c0.hex_97.Thm_Montgomery_disjoint_of_disjoint_image
public import Theorems.hex_d1.hex_c9.Thm_Montgomery_injOn_part_of_isClique


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) {I I₀ : Finset (Fin r)} (hI : I₀ ⊆ I)
    {s : Finset V} (hs : s ∈ cl G part I₀) :
    #{K ∈ cl G part I | s ⊆ K} = #{T ∈ cl G part (I \ I₀) | ∀ t ∈ T, ∀ a ∈ s, G.Adj a t} := by
  rw [mem_cl_iff hG] at hs
  obtain ⟨hsc, hsI⟩ := hs
  apply card_nbij' (fun K => K \ s) (fun T => T ∪ s)
  · intro K hK
    simp only [mem_coe] at hK ⊢
    rw [mem_filter, mem_cl_iff hG] at hK
    obtain ⟨⟨hKc, hKI⟩, hsK⟩ := hK
    have hinj := injOn_part_of_isClique hG hKc
    rw [mem_filter, mem_cl_iff hG]
    refine ⟨⟨SimpleGraph.IsClique.subset (coe_subset.2 sdiff_subset) hKc, ?_⟩, ?_⟩
    · ext i
      simp only [mem_image, mem_sdiff]
      constructor
      · rintro ⟨x, ⟨hxK, hxs⟩, rfl⟩
        refine ⟨by rw [← hKI]; exact mem_image_of_mem part hxK, ?_⟩
        rw [← hsI, mem_image]
        rintro ⟨a, has, hax⟩
        exact hxs (hinj (hsK has) hxK hax ▸ has)
      · rintro ⟨hiI, hiI₀⟩
        rw [← hKI, mem_image] at hiI
        obtain ⟨x, hxK, rfl⟩ := hiI
        refine ⟨x, ⟨hxK, fun hxs => hiI₀ ?_⟩, rfl⟩
        rw [← hsI]
        exact mem_image_of_mem part hxs
    · intro t ht a ha
      rw [mem_sdiff] at ht
      exact hKc (hsK ha) ht.1 fun h => ht.2 (h ▸ ha)
  · intro T hT
    simp only [mem_coe] at hT ⊢
    rw [mem_filter, mem_cl_iff hG] at hT
    obtain ⟨⟨hTc, hTI⟩, hadj⟩ := hT
    rw [mem_filter, mem_cl_iff hG]
    refine ⟨⟨?_, ?_⟩, subset_union_right⟩
    · rw [coe_union]
      exact Set.pairwise_union.2
        ⟨hTc, hsc, fun a ha b hb _ => ⟨(hadj a ha b hb).symm, hadj a ha b hb⟩⟩
    · rw [image_union, hTI, hsI, sdiff_union_of_subset hI]
  · intro K hK
    exact sdiff_union_of_subset (mem_filter.1 hK).2
  · intro T hT
    simp only [mem_coe] at hT ⊢
    rw [mem_filter, mem_cl_iff hG] at hT
    apply union_sdiff_cancel_right
    apply disjoint_of_disjoint_image (part := part)
    rw [hT.1.2, hsI]
    exact sdiff_disjoint
end Montgomery
