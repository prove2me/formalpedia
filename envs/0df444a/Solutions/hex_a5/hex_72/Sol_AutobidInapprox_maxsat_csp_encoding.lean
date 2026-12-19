-- Prove2me | solution 1 for AutobidInapprox.maxsat_csp_encoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:04:02.607389+00:00
-- url     : https://prove2.me/submissions/7718f19c-7d19-4bf8-a752-7ca593e70a1a

import Mathlib

theorem solution {d : ℕ} (F : Finset (Finset (Fin d × Bool))) :
    (∀ a : Fin d → Bool,
      (∀ i, (Finset.univ.filter (fun σ : Bool => a i = σ)).card = 1) ∧
      (F.filter (fun C => ∃ l ∈ C, a l.1 = l.2)).card =
        (F.filter (fun C => ∃ i σ, (i, σ) ∈ C ∧ a i = σ)).card) ∧
    (∀ z : Fin d → Bool → Prop, (∀ i, ∃! σ, z i σ) →
      ∃ a : Fin d → Bool, ∀ i σ, z i σ ↔ a i = σ) := by
  refine ⟨fun a => ⟨fun i => ?_, ?_⟩, fun z hz => ?_⟩
  · rw [Finset.card_eq_one]
    exact ⟨a i, by ext σ; simp [eq_comm]⟩
  · congr 1
    ext C
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hC, ⟨i, σ⟩, hl, h⟩; exact ⟨hC, i, σ, hl, h⟩
    · rintro ⟨hC, i, σ, hl, h⟩; exact ⟨hC, ⟨i, σ⟩, hl, h⟩
  · choose a ha hu using hz
    exact ⟨a, fun i σ => ⟨fun h => (hu i σ h).symm, fun h => h ▸ ha i⟩⟩
