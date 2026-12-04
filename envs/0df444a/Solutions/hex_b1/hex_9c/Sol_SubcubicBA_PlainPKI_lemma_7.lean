-- Prove2me | solution 1 for SubcubicBA.PlainPKI.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:17:03.49927+00:00
-- url     : https://prove2.me/submissions/d88556b1-c0b4-4b63-a4ea-ee449d2c0e18

import Mathlib
import Definitions.hex_07.hex_8d.Def_SubcubicBA_PlainPKI_Graphs

open SubcubicBA.PlainPKI

theorem solution (n : ℕ) (G₁ : Fin n → Finset (Fin n))
    (hG₁ : IsDisperser G₁ ((n : ℝ) / 20) (7 * (n : ℝ) / 10)) (S H : Finset (Fin n))
    (hH : 4 * (n : ℝ) / 10 ≤ (H.card : ℝ)) :
    (S.card : ℝ) - (n : ℝ) / 20 ≤
      ((H.biUnion fun q => S.filter fun s => q ∈ G₁ s).card : ℝ) := by
  classical
  set S' := S.filter (fun s => ∀ q ∈ H, q ∉ G₁ s) with hS'
  have hsub : S'.biUnion G₁ ⊆ Hᶜ := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨s, hs, hqs⟩ := hq
    rw [Finset.mem_compl]; intro hqH
    exact (Finset.mem_filter.mp hs).2 q hqH hqs
  have hHle : H.card ≤ n := by simpa using H.card_le_univ
  have hcompl : ((Hᶜ).card : ℝ) = n - H.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hHle]
  have hSle : S.card ≤ n := by simpa using S.card_le_univ
  have hS'lt : (S'.card : ℝ) < n / 20 ∨ n = 0 := by
    by_cases hn : n = 0
    · right; exact hn
    left; by_contra hge; push_neg at hge
    have h1 := hG₁ S' hge
    have h2 : ((S'.biUnion G₁).card : ℝ) ≤ (Hᶜ).card := by exact_mod_cast Finset.card_le_card hsub
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    linarith
  have heq : (H.biUnion fun q => S.filter fun s => q ∈ G₁ s) = S.filter (fun s => s ∉ S') := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_filter, hS', not_and, not_forall, not_not]
    constructor
    · rintro ⟨q, hq, hs, hqs⟩; exact ⟨hs, fun _ => ⟨q, hq, hqs⟩⟩
    · rintro ⟨hs, h⟩; obtain ⟨q, hq, hqs⟩ := h hs; exact ⟨q, hq, hs, hqs⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun s => s ∈ S')
  have hfS' : S.filter (fun s => s ∈ S') = S' := by
    ext s; simp only [Finset.mem_filter, hS']; tauto
  rw [hfS'] at hsplit
  rw [heq]
  have hc : ((S.filter (fun s => s ∉ S')).card : ℝ) = S.card - S'.card := by
    have : ((S'.card + (S.filter (fun s => s ∉ S')).card : ℕ) : ℝ) = S.card := by exact_mod_cast hsplit
    push_cast at this; linarith
  rw [hc]
  rcases hS'lt with h | h
  · linarith
  · subst h
    have h0 : S.card = 0 := by omega
    have h1 : S'.card = 0 := by omega
    rw [h0, h1]; norm_num
