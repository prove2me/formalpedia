-- Prove2me | solution 1 for QuantumGeneRegulation.T32_sos_detuning_nogo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:03:04.538239+00:00
-- url     : https://prove2.me/submissions/236e0866-d18c-4907-aadb-60de68504993

import Mathlib.Tactic

theorem solution (A : Int) (hA : 0 ≤ A) :
    A * (A * A) - 2 * (A * A) + A + 2 = A * ((A - 1) * (A - 1)) + 2 ∧
    0 < A * (A * A) - 2 * (A * A) + A + 2 := by
  have e : A * (A * A) - 2 * (A * A) + A + 2 = A * ((A - 1) * (A - 1)) + 2 := by ring
  refine ⟨e, ?_⟩
  rw [e]
  have : 0 ≤ A * ((A - 1) * (A - 1)) := mul_nonneg hA (mul_self_nonneg _)
  linarith
