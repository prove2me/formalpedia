-- Prove2me | solution 1 for FranklKupavskii2022.EMC.emcMax_one_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:41.667387+00:00
-- url     : https://prove2.me/submissions/e4c7af19-f673-4c85-8593-b683e52abc4d

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax

open FranklKupavskii2022.EMC


theorem emb_le_emcMax (n k s : ℕ) (G : Finset (Finset ℕ))
    (hG : G ⊆ (Finset.Icc 1 n).powersetCard k) (hν : matchingNumber G ≤ s) :
    G.card ≤ emcMax n k s := by
  unfold emcMax
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hG, hν⟩)

theorem emb_matching_card_le (F M : Finset (Finset ℕ)) (hMF : M ⊆ F)
    (hM : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) : M.card ≤ matchingNumber F := by
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMF, hM⟩)

theorem emb_matchingNumber_le (F : Finset (Finset ℕ)) (b : ℕ)
    (h : ∀ M ⊆ F, (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → M.card ≤ b) :
    matchingNumber F ≤ b := by
  unfold matchingNumber
  apply Finset.sup_le
  intro M hM
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact h M hM.1 hM.2

theorem emb_emcMax_le (n k s b : ℕ)
    (h : ∀ G ⊆ (Finset.Icc 1 n).powersetCard k, matchingNumber G ≤ s → G.card ≤ b) :
    emcMax n k s ≤ b := by
  unfold emcMax
  apply Finset.sup_le
  intro G hG
  rw [Finset.mem_filter, Finset.mem_powerset] at hG
  exact h G hG.1 hG.2


theorem solution (n s : ℕ) : emcMax n 1 s ≤ s := by
  apply emb_emcMax_le
  intro G hG hν
  refine le_trans (emb_matching_card_le G G le_rfl ?_) hν
  intro A hA B hB hne
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (hG hA)).2
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (hG hB)).2
  rw [Finset.disjoint_singleton]
  intro h; exact hne (by rw [h])
