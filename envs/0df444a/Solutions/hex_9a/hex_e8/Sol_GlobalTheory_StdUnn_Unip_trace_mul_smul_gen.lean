-- Prove2me | solution 1 for GlobalTheory.StdUnn.Unip.trace_mul_smul_gen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:11:39.860696+00:00
-- url     : https://prove2.me/submissions/2db18e2a-0c1c-4d02-854e-884d22ec0e5b

import Mathlib
theorem solution {R : Type} [CommRing R] {n : ℕ} (s : R) (T b : Matrix (Fin n) (Fin n) R) :
    Matrix.trace (T * (s • b)) = s * Matrix.trace (b * T) := by
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul]
