-- Prove2me | solution 2 for LefebvreLemmas.alg_positive_symmetric_part_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:43:11.902266+00:00
-- url     : https://prove2.me/submissions/29cf370a-00bb-4529-9e32-e5558f381097

import Mathlib

set_option autoImplicit false

theorem solution {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : ∀ v : n → ℝ, v ≠ 0 → 0 < dotProduct v ((A + A.transpose).mulVec v)) : A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := hA v hv
  have e : dotProduct v (A.transpose.mulVec v) = dotProduct v (A.mulVec v) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  rw [Matrix.add_mulVec, dotProduct_add, e, hAv, dotProduct_zero, add_zero] at hpos
  exact lt_irrefl _ hpos
