-- Prove2me | solution 1 for CatalyticNC2.rankC_ordC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:54:40.884124+00:00
-- url     : https://prove2.me/submissions/3f286ae1-da6a-4e21-b1c5-04f26a74fe2d

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
import Theorems.hex_6d.hex_90.Thm_CatalyticNC2_ordC_rankC
open CatalyticNC2

theorem solution (w : ℕ) (hw : 0 < w) (j : ℕ) (X : Finset (Fin w))
    (hX : InLevel (j + 2) X) (i : ℕ) (hi : i < X.card) :
    ordC w hw X i ∈ X ∧ rankC X (ordC w hw X i) = i := by
  classical
  have himg : X.image (rankC X) = Finset.range X.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_range.2 (ordC_rankC w hw j X hX x hx).1
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro x hx y hy hxy
      exact (ordC_rankC w hw j X hX x hx).2.2 y hy hxy
  have : i ∈ X.image (rankC X) := by rw [himg]; exact Finset.mem_range.2 hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 this
  rw [(ordC_rankC w hw j X hX x hx).2.1]
  exact ⟨hx, rfl⟩
