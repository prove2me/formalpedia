-- Prove2me | solution 1 for WangZeng2026.girth_upper
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:29:21.148126+00:00
-- url     : https://prove2.me/submissions/dc48507b-9a4b-4b9b-8703-b82f1cbd57c8

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib
namespace WangZeng2026

open Finset

theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (k g : ℕ) (hk : 1 ≤ k) (f : Fin g → V) (hf : IsCycle D g f)
    (hd : MinOutGE D univ (k + g)) : HasPartition D k 1 := by
  obtain ⟨hg2, hinj, hcyc⟩ := hf
  set B : Finset V := Finset.univ.image f with hB
  have hBc : B.card = g := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hBB : univ \ (univ \ B) = B := by ext; simp
  refine ⟨univ \ B, ?_, ?_, ?_, ?_⟩
  · have h1 := hd (f ⟨0, by omega⟩) (Finset.mem_univ _)
    have h2 : outIn D (f ⟨0, by omega⟩) univ ≤ Fintype.card V := by unfold outIn; exact Finset.card_le_univ _
    rw [Finset.nonempty_iff_ne_empty]
    intro h; rw [Finset.sdiff_eq_empty_iff_subset] at h
    have := Finset.card_le_card h; rw [Finset.card_univ, hBc] at this; omega
  · rw [hBB]; exact ⟨f ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro v hv
    have h1 := hd v (Finset.mem_univ _)
    unfold outIn at h1 ⊢
    have : (univ.filter (fun w => D v w)).card ≤ ((univ \ B).filter (fun w => D v w)).card + B.card := by
      calc (univ.filter (fun w => D v w)).card ≤ ((univ \ B).filter (fun w => D v w) ∪ B).card := by
            apply Finset.card_le_card
            intro w hw
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            rw [Finset.mem_filter] at hw
            by_cases hwB : w ∈ B
            · right; exact hwB
            · left; exact ⟨⟨Finset.mem_univ _, hwB⟩, hw.2⟩
      _ ≤ _ := Finset.card_union_le _ _
    omega
  · rw [hBB]; intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    unfold outIn
    exact Finset.card_pos.mpr ⟨f (finRotate g i), Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hcyc i⟩⟩

end WangZeng2026

