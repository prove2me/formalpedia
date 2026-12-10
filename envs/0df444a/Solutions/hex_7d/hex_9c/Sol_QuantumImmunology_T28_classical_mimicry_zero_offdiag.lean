-- Prove2me | solution 1 for QuantumImmunology.T28_classical_mimicry_zero_offdiag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:30:53.740074+00:00
-- url     : https://prove2.me/submissions/8b680afa-7081-4992-b5f5-4f1c4f79d1bf

theorem solution (x S : Int) :
    (x = 0 → x * (S - x) = 0) ∧ (x = S → x * (S - x) = 0) := by
  constructor
  · intro h; simp [h]
  · intro h; simp [h]
