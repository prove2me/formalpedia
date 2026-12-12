-- Prove2me | solution 1 for NonAbelianSidonDichotomy.p4Eq_true_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:46:33.909803+00:00
-- url     : https://prove2.me/submissions/119ec0f4-bc01-41c7-ac2b-2f7006a792ff

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy
theorem solution (p q : Perm4) : p4Eq p q = true ↔ ∀ i : Fin 4, p i = q i := by
  unfold p4Eq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i
    obtain ⟨i, hi⟩ := i
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  · intro h
    exact ⟨⟨⟨h _, h _⟩, h _⟩, h _⟩
