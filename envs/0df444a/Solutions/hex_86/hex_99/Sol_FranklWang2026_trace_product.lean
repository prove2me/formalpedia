-- Prove2me | solution 1 for FranklWang2026.trace_product
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:03:01.639948+00:00
-- url     : https://prove2.me/submissions/5c470288-db39-4656-b3e5-46f2ccc7b412

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib
open FranklWang2026

open Finset

theorem solution {α : Type*} [Fintype α] [DecidableEq α] {ℓ : ℕ} (Y : Fin ℓ → Finset α) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A ⊆ univ.sup Y) :
    F.card ≤ ∏ i, (trace F (Y i)).card := by
  classical
  rw [← Fintype.card_piFinset (fun i => trace F (Y i))]
  apply Finset.card_le_card_of_injOn (fun A i => A ∩ Y i)
  · intro A hA
    simp only [Finset.mem_coe] at hA
    simp only [Finset.mem_coe, Fintype.mem_piFinset, trace, Finset.mem_image]
    exact fun i => ⟨A, hA, rfl⟩
  · intro A hA B hB h
    simp only [Finset.mem_coe] at hA hB
    have h' : ∀ i, A ∩ Y i = B ∩ Y i := fun i => congrFun h i
    have hA' := hF A hA
    have hB' := hF B hB
    ext x
    constructor
    · intro hx
      obtain ⟨i, -, hi⟩ := Finset.mem_sup.mp (hA' hx)
      have h1 : x ∈ A ∩ Y i := Finset.mem_inter.mpr ⟨hx, hi⟩
      rw [h' i] at h1
      exact (Finset.mem_inter.mp h1).1
    · intro hx
      obtain ⟨i, -, hi⟩ := Finset.mem_sup.mp (hB' hx)
      have h1 : x ∈ B ∩ Y i := Finset.mem_inter.mpr ⟨hx, hi⟩
      rw [← h' i] at h1
      exact (Finset.mem_inter.mp h1).1


