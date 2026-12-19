-- Prove2me | solution 1 for erdos825_esymm_step
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T03:46:08.797471+00:00
-- url     : https://prove2.me/submissions/bf147c6e-b236-4468-aece-be19a6184ab2

import Mathlib

open Finset BigOperators

theorem solution {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * ∑ A ∈ s.powersetCard k, ∏ i ∈ A, r i ≤
      (∑ B ∈ s.powersetCard (k - 1), ∏ i ∈ B, r i) * ∑ i ∈ s, r i := by
  have hL : (k : ℝ) * ∑ A ∈ s.powersetCard k, ∏ i ∈ A, r i
      = ∑ A ∈ s.powersetCard k, ∑ i ∈ A, ∏ j ∈ A, r j := by
    rw [mul_sum]
    refine sum_congr rfl (fun A hA => ?_)
    rw [sum_const, (mem_powersetCard.mp hA).2, nsmul_eq_mul]
  have hbij : ∑ A ∈ s.powersetCard k, ∑ i ∈ A, ∏ j ∈ A, r j
      = ∑ B ∈ s.powersetCard (k - 1), ∑ i ∈ s \ B, ∏ j ∈ insert i B, r j := by
    have h1 : ∑ p ∈ (s.powersetCard k).sigma (fun A => A), ∏ j ∈ p.1, r j =
        ∑ A ∈ s.powersetCard k, ∑ i ∈ A, ∏ j ∈ A, r j := by rw [sum_sigma]
    have h2 : ∑ q ∈ (s.powersetCard (k - 1)).sigma (fun B => s \ B), ∏ j ∈ insert q.2 q.1, r j =
        ∑ B ∈ s.powersetCard (k - 1), ∑ i ∈ s \ B, ∏ j ∈ insert i B, r j := by rw [sum_sigma]
    rw [← h1, ← h2]
    refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun q _ => ⟨insert q.2 q.1, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, i⟩ hp
      simp only [mem_sigma, mem_powersetCard, id_eq] at hp ⊢
      obtain ⟨⟨hAs, hAk⟩, hiA⟩ := hp
      refine ⟨⟨(erase_subset i A).trans hAs, by rw [card_erase_of_mem hiA, hAk]⟩, ?_⟩
      exact mem_sdiff.mpr ⟨hAs hiA, notMem_erase i A⟩
    · rintro ⟨B, i⟩ hq
      simp only [mem_sigma, mem_powersetCard, mem_sdiff, id_eq] at hq ⊢
      obtain ⟨⟨hBs, hBk⟩, his, hiB⟩ := hq
      refine ⟨⟨insert_subset his hBs, ?_⟩, mem_insert_self i B⟩
      rw [card_insert_of_notMem hiB, hBk]
      omega
    · rintro ⟨A, i⟩ hp
      simp only [mem_sigma, id_eq] at hp
      simp [insert_erase hp.2]
    · rintro ⟨B, i⟩ hq
      simp only [mem_sigma, mem_sdiff] at hq
      simp [erase_insert hq.2.2]
    · rintro ⟨A, i⟩ hp
      simp only [mem_sigma] at hp
      simp [insert_erase hp.2]
  have hR : ∑ B ∈ s.powersetCard (k - 1), ∑ i ∈ s \ B, ∏ j ∈ insert i B, r j
      ≤ (∑ B ∈ s.powersetCard (k - 1), ∏ j ∈ B, r j) * ∑ i ∈ s, r i := by
    rw [sum_mul]
    refine sum_le_sum (fun B hB => ?_)
    have hBs := (mem_powersetCard.mp hB).1
    have hPB : 0 ≤ ∏ j ∈ B, r j := prod_nonneg (fun j hj => hr j (hBs hj))
    rw [mul_sum]
    calc ∑ i ∈ s \ B, ∏ j ∈ insert i B, r j
        = ∑ i ∈ s \ B, (∏ j ∈ B, r j) * r i := by
          refine sum_congr rfl (fun i hi => ?_)
          rw [prod_insert (mem_sdiff.mp hi).2, mul_comm]
      _ ≤ ∑ i ∈ s, (∏ j ∈ B, r j) * r i :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset
            (fun i hi _ => mul_nonneg hPB (hr i hi))
  rw [hL, hbij]
  exact hR
