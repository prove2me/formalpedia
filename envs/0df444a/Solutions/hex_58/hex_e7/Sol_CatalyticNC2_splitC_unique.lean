-- Prove2me | solution 1 for CatalyticNC2.splitC_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:54:39.382273+00:00
-- url     : https://prove2.me/submissions/1827b315-0923-4266-be27-b3ceb3877688

import Mathlib
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
open CatalyticNC2

namespace CatalyticNC2.Sol_splitC_unique

theorem pr_facts (S : Finset ℕ) (hL : (longStarts S).Nonempty) :
    splitP S + halfCard S + 3 ≤ splitR S ∧
    (∀ y, splitP S ≤ y → y < splitR S → y ∈ S) ∧
    splitR S ∉ S ∧
    (∀ x ∈ S, x + 1 ≠ splitP S) ∧
    (∀ x ∈ longStarts S, splitP S ≤ x) ∧
    Finset.Ico (splitP S) (splitP S + halfCard S + 3) ⊆ S := by
  have hp : splitP S = (longStarts S).min' hL := by unfold splitP; rw [dif_pos hL]
  have hpL : splitP S ∈ longStarts S := by rw [hp]; exact Finset.min'_mem _ hL
  have hpmin : ∀ x ∈ longStarts S, splitP S ≤ x := fun x hx => by
    rw [hp]; exact Finset.min'_le _ _ hx
  have hpmin' := hpmin
  unfold longStarts at hpL hpmin
  rw [Finset.mem_filter] at hpL
  obtain ⟨hpS, hpI⟩ := hpL
  have hrspec : splitP S ≤ splitR S ∧ splitR S ∉ S :=
    Nat.find_spec (exists_ge_notMem S (splitP S))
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
  exact ⟨hlen, hrun, hrspec.2, hpX, hpmin', hpI⟩

theorem mem_longStarts {S : Finset ℕ} {a b : ℕ} (hlen : a + halfCard S + 3 ≤ b)
    (hrun : ∀ y, a ≤ y → y < b → y ∈ S) :
    a ∈ longStarts S ∧ Finset.Ico a (a + halfCard S + 3) ⊆ S := by
  have hI : Finset.Ico a (a + halfCard S + 3) ⊆ S := fun y hy => by
    rw [Finset.mem_Ico] at hy
    exact hrun y hy.1 (by omega)
  unfold longStarts
  rw [Finset.mem_filter]
  exact ⟨⟨hrun a le_rfl (by omega), hI⟩, hI⟩

end CatalyticNC2.Sol_splitC_unique

open CatalyticNC2.Sol_splitC_unique in
theorem solution (S : Finset ℕ) :
    ((longStarts S).Nonempty ↔
      ∃ a b, a + halfCard S + 3 ≤ b ∧ (∀ y, a ≤ y → y < b → y ∈ S) ∧ b ∉ S ∧
        ∀ x ∈ S, x + 1 ≠ a) ∧
    ∀ a b, a + halfCard S + 3 ≤ b → (∀ y, a ≤ y → y < b → y ∈ S) → b ∉ S →
      (∀ x ∈ S, x + 1 ≠ a) → splitP S = a ∧ splitR S = b := by
  classical
  refine ⟨⟨fun hL => ?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4, -, -⟩ := pr_facts S hL
    exact ⟨splitP S, splitR S, h1, h2, h3, h4⟩
  · rintro ⟨a, b, hlen, hrun, -, -⟩
    exact ⟨a, (mem_longStarts hlen hrun).1⟩
  · intro a b hlen hrun hb ha
    obtain ⟨haL, haI⟩ := mem_longStarts hlen hrun
    obtain ⟨h1, h2, h3, h4, h5, hpI⟩ := pr_facts S ⟨a, haL⟩
    have hpa : splitP S ≤ a := h5 a haL
    have hov : a < splitP S + halfCard S + 3 := by
      by_contra hcon
      have hsub : Finset.Ico (splitP S) (splitP S + halfCard S + 3) ⊆
          S \ Finset.Ico a (a + halfCard S + 3) := by
        intro y hy
        rw [Finset.mem_sdiff]
        refine ⟨hpI hy, fun hy' => ?_⟩
        rw [Finset.mem_Ico] at hy hy'
        omega
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_sdiff_add_card_eq_card haI
      rw [Nat.card_Ico] at hc1 hc2
      unfold halfCard at hc1 hc2
      omega
    have hap : splitP S = a := by
      by_contra hne
      exact ha (a - 1) (h2 (a - 1) (by omega) (by omega)) (by omega)
    refine ⟨hap, ?_⟩
    have hrb : splitR S ≤ b :=
      Nat.find_min' (exists_ge_notMem S (splitP S)) ⟨by omega, hb⟩
    by_contra hne
    exact h3 (hrun (splitR S) (by omega) (by omega))
