-- Prove2me | solution 1 for CatalyticNC2.splitC_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:54:38.597904+00:00
-- url     : https://prove2.me/submissions/15f31822-22e3-49f4-a1d8-d733b4a1859b

import Mathlib
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
open CatalyticNC2

theorem solution (S : Finset ℕ) (h : useSplit S) :
    splitP S + halfCard S + 3 ≤ splitR S ∧
    (∀ y, splitP S ≤ y → y < splitR S → y ∈ S) ∧
    splitR S ∉ S ∧
    (∀ x ∈ S, x + 1 ≠ splitP S) ∧
    rightEnds (splitD S) = (rightEnds S).erase (splitR S - 1) ∧
    splitG S ∈ rightEnds (splitD S) ∧
    (∀ y ∈ rightEnds (splitD S), splitG S ≤ y) ∧
    (∃ y ∈ splitD S, splitG S < y) := by
  classical
  obtain ⟨h64, hL⟩ := h
  have hp : splitP S = (longStarts S).min' hL := by unfold splitP; rw [dif_pos hL]
  have hpL : splitP S ∈ longStarts S := by rw [hp]; exact Finset.min'_mem _ hL
  have hpmin : ∀ x ∈ longStarts S, splitP S ≤ x := fun x hx => by
    rw [hp]; exact Finset.min'_le _ _ hx
  unfold longStarts at hpL hpmin
  rw [Finset.mem_filter] at hpL
  obtain ⟨hpS, hpI⟩ := hpL
  have hrspec : splitP S ≤ splitR S ∧ splitR S ∉ S := Nat.find_spec (exists_ge_notMem S (splitP S))
  have hrun : ∀ y, splitP S ≤ y → y < splitR S → y ∈ S := by
    intro y h1 h2
    by_contra hy
    have : splitR S ≤ y := Nat.find_min' (exists_ge_notMem S (splitP S)) ⟨h1, hy⟩
    omega
  have hlen : splitP S + halfCard S + 3 ≤ splitR S := by
    by_contra hcon
    exact hrspec.2 (hpI (Finset.mem_Ico.2 ⟨hrspec.1, by omega⟩))
  have hpX : ∀ x ∈ S, x + 1 ≠ splitP S := by
    intro x hx hxp
    have := hpmin x (Finset.mem_filter.2 ⟨hx, fun y hy => by
      rw [Finset.mem_Ico] at hy
      by_cases hyx : y = x
      · subst hyx; exact hx
      · exact hpI (Finset.mem_Ico.2 ⟨by omega, by omega⟩)⟩)
    omega
  have hRED : rightEnds (splitD S) = (rightEnds S).erase (splitR S - 1) := by
    ext x
    unfold rightEnds splitD
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hxS, hxC⟩, hx1⟩
      have hx1S : x + 1 ∉ S := by
        intro hx1S
        have hx1C : splitP S ≤ x + 1 ∧ x + 1 < splitR S := by
          by_contra hcon
          exact hx1 ⟨hx1S, hcon⟩
        exact hpX x hxS (by omega)
      exact ⟨by omega, hxS, hx1S⟩
    · rintro ⟨hne, hxS, hx1S⟩
      refine ⟨⟨hxS, fun hxC => ?_⟩, fun h => hx1S h.1⟩
      exact hx1S (hrun (x + 1) (by omega) (by omega))
  have hcard : 63 ≤ (rightEnds (splitD S)).card := by
    rw [hRED]
    have := Finset.pred_card_le_card_erase (s := rightEnds S) (a := splitR S - 1)
    omega
  have hne : (rightEnds (splitD S)).Nonempty := Finset.card_pos.1 (by omega)
  have hg : splitG S = (rightEnds (splitD S)).min' hne := by unfold splitG; rw [dif_pos hne]
  have hgmem : splitG S ∈ rightEnds (splitD S) := by rw [hg]; exact Finset.min'_mem _ hne
  have hgmin : ∀ y ∈ rightEnds (splitD S), splitG S ≤ y := fun y hy => by
    rw [hg]; exact Finset.min'_le _ _ hy
  refine ⟨hlen, hrun, hrspec.2, hpX, hRED, hgmem, hgmin, ?_⟩
  obtain ⟨y, hy, hyg⟩ := Finset.exists_mem_ne (by omega : 1 < (rightEnds (splitD S)).card) (splitG S)
  have := hgmin y hy
  refine ⟨y, ?_, by omega⟩
  unfold rightEnds at hy
  exact (Finset.mem_filter.1 hy).1
