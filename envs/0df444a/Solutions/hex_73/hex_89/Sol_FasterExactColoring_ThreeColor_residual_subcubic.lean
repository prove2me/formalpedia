-- Prove2me | solution 1 for FasterExactColoring.ThreeColor.residual_subcubic
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T14:32:22.359981+00:00
-- url     : https://prove2.me/submissions/9e4c862c-5679-4ead-8b58-ebeca140ceb3

import Definitions.hex_30.hex_1e.Def_FasterExactColoring_ThreeColor_BushyForest

open FasterExactColoring.ThreeColor Finset

theorem solution (n : ℕ) (G : GraphInput n) (F : ForestData n)
  (h : forestPreprocessed G F) :
  (∀ v ∈ F.outside, degreeIn G F.outside v ≤ 3) ∧
  F.threeVertices G = F.D G ∪ F.T G ∧
  (F.threeVertices G).card = (F.D G).card + (F.T G).card ∧
  (∀ v ∈ F.T G, degreeIn G F.outside v = 3 ∧ degree G v = 3) := by
  have hmax := h.2.2.1
  have ht : ∀ v ∈ F.T G, degreeIn G F.outside v = 3 ∧ degree G v = 3 := by
    intro v hv
    obtain ⟨hout, hn⟩ := mem_sdiff.mp hv
    have hg : degree G v = degreeIn G F.outside v := by
      unfold degree degreeIn
      congr 1
      ext w
      simp only [mem_filter, vertices, mem_univ, true_and]
      refine ⟨fun hadj => ⟨?_, hadj⟩, And.right⟩
      apply mem_sdiff.mpr; refine ⟨mem_univ _, fun hw => ?_⟩
      by_cases hl : w ∈ F.leaves
      · exact hn (mem_filter.mpr ⟨hout, w, hl, hadj.symm⟩)
      · have hw' : w ∈ F.internal := mem_sdiff.mpr ⟨hw, hl⟩
        have hz := hmax.2.1 w hw'
        have pos := card_pos.mpr (show (F.outside.filter (G.graph.Adj w)).Nonempty from
          ⟨v, mem_filter.mpr ⟨hout, hadj.symm⟩⟩)
        change (F.outside.filter (G.graph.Adj w)).card = 0 at hz
        omega
    have hu := hmax.2.2.2 v hout
    have hl := h.1 v
    omega
  have he : F.threeVertices G = F.D G ∪ F.T G := by
    ext v
    constructor
    · intro hv; obtain ⟨ho, hd⟩ := mem_filter.mp hv
      by_cases hs : v ∈ F.S G
      · exact mem_union_left _ (mem_filter.mpr ⟨hs, hd⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨ho, hs⟩)
    · intro hv; rcases mem_union.mp hv with hd | hT
      · obtain ⟨hs, deg⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨(mem_filter.mp hs).1, deg⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp hT).1, (ht v hT).1⟩
  have dis : Disjoint (F.D G) (F.T G) := disjoint_left.mpr fun _ hd hT =>
    (mem_sdiff.mp hT).2 (mem_filter.mp hd).1
  exact ⟨hmax.2.2.2, he, he ▸ card_union_of_disjoint dis, ht⟩
