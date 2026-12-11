-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T32_sos_detuning_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:05:38.190166+00:00
-- url     : https://prove2.me/submissions/8167a230-09eb-4033-a0a0-c95fe4cb923a

import Mathlib

theorem solution (A : Int) (hA : 0 ≤ A) :
    A * (A * A) - 2 * (A * A) + A + 2 = A * ((A - 1) * (A - 1)) + 2 ∧
    0 < A * (A * A) - 2 * (A * A) + A + 2 := by
  have e : A * (A * A) - 2 * (A * A) + A + 2 = A * ((A - 1) * (A - 1)) + 2 := by ring
  refine ⟨e, ?_⟩
  rw [e]
  have : 0 ≤ A * ((A - 1) * (A - 1)) := mul_nonneg hA (mul_self_nonneg _)
  linarith
