-- Prove2me | solution 1 for Sublemma.MO.mo_356257
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:30:39.292486+00:00
-- url     : https://prove2.me/submissions/107a37d0-234d-4ace-86f8-a5ed986cacd2

import Mathlib

set_option autoImplicit false


theorem solution : ∀ a b : ℝ,
    Matrix.det !![(0:ℝ), 0; a, b] = 0 ∧
    Matrix.det !![(0:ℝ), a; b, 0] = -a * b ∧
    (Matrix.det !![(0:ℝ), a; b, 0] ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0) := by
  intro a b
  simp [Matrix.det_fin_two]
