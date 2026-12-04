-- Prove2me | solution 1 for LefebvreLemmas.alg_positive_symmetric_part_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:42:09.066696+00:00
-- url     : https://prove2.me/submissions/9c9a8738-15a7-454d-bc5c-36e7b121abc8

import Mathlib

set_option autoImplicit false
theorem solution {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : ∀ v : n → ℝ, v ≠ 0 → 0 < dotProduct v ((A + A.transpose).mulVec v)) : A.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hp := hA v hv
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec, hz, dotProduct_zero, add_zero, lt_self_iff_false] at hp
