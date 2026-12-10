-- Prove2me | solution 2 for GlobalTheory.HighWt.sum_fin_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T11:58:14.841334+00:00
-- url     : https://prove2.me/submissions/61f18542-0025-4857-8e69-2526f24b9649

import Mathlib

set_option autoImplicit false

theorem solution {N : ℕ} (h : 0 < N) (g : Fin N → ℕ) : ∑ b : Fin N with b.val < 1, g b = g ⟨0, h⟩ := by
  have : (Finset.univ.filter (fun b : Fin N => b.val < 1)) = {⟨0, h⟩} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hb; exact Fin.ext (by simp; omega)
    · rintro rfl; simp
  rw [this, Finset.sum_singleton]
