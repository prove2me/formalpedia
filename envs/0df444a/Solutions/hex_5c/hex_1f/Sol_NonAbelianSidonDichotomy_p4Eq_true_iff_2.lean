-- Prove2me | solution 2 for NonAbelianSidonDichotomy.p4Eq_true_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:03:48.368207+00:00
-- url     : https://prove2.me/submissions/198c2a8a-5855-41d9-9a5c-5947a8a61ca5

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution (p q : Perm4) : p4Eq p q = true ↔ ∀ i : Fin 4, p i = q i := by
  constructor
  · intro h i
    simp only [p4Eq, Bool.and_eq_true, beq_iff_eq] at h
    match i with
    | ⟨0, _⟩ => exact h.1.1.1
    | ⟨1, _⟩ => exact h.1.1.2
    | ⟨2, _⟩ => exact h.1.2
    | ⟨3, _⟩ => exact h.2
  · intro h
    simp only [p4Eq, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩, h ⟨2, by decide⟩⟩, h ⟨3, by decide⟩⟩
