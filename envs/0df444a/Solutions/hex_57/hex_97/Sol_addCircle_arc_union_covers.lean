-- Prove2me | solution 1 for addCircle_arc_union_covers
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:41:22.093794+00:00
-- url     : https://prove2.me/submissions/3af45193-a411-481f-b462-ee2836b6adfb

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks

set_option autoImplicit true
open Set
noncomputable section
theorem _root_.solution {c d : ℝ} (hcd : c ≤ d) (hlen : d < c + 1) :
    (((↑) : ℝ → AddCircle (1:ℝ)) '' Icc c d) ∪
      (((↑) : ℝ → AddCircle (1:ℝ)) '' Ioo d (c + 1)) = univ := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  rw [← image_union]
  have hsets : Icc c d ∪ Ioo d (c + 1) = Ico c (c + 1) := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioo, mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, lt_of_le_of_lt h2 hlen⟩
      · exact ⟨hcd.trans h1.le, h2⟩
    · rintro ⟨h1, h2⟩
      rcases le_or_gt x d with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
  rw [hsets]
  exact AddCircle.coe_image_Ico_eq 1 c
