-- Prove2me | solution 2 for QuantumBiologicalClocks.T33_threshold_ordering_cl_lt_tur
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:20:14.840213+00:00
-- url     : https://prove2.me/submissions/bbd5b9ef-c7c6-4e46-b700-64034fb9c597

theorem solution (S : Int) (hS : 0 < S) :
    0 < S ∧ S < 5 * S := by
  exact ⟨by omega, by omega⟩
