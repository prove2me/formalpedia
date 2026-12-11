-- Prove2me | solution 2 for QuantumBiologicalClocks.T23_book_taylor_coeff_strictly_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:18:05.061192+00:00
-- url     : https://prove2.me/submissions/e74ed96d-daf8-4a77-a587-cd62e8ba6e1b

theorem solution (k : Int) (hk : 2 ≤ k) :
    3 * (2 * k - 1) - (2 * k + 1) = 4 * (k - 1) ∧ 0 < 4 * (k - 1) := by
  exact ⟨by omega, by omega⟩
