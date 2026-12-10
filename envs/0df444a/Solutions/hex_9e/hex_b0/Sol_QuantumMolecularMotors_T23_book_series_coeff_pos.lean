-- Prove2me | solution 1 for QuantumMolecularMotors.T23_book_series_coeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:18:26.977897+00:00
-- url     : https://prove2.me/submissions/c08c8c55-1f97-4a5d-97b8-61bc97c531b7

theorem solution (k : Int) (hk : 2 ≤ k) :
    3 * (2 * k - 1) - (2 * k + 1) = 4 * (k - 1) ∧ 0 < 4 * (k - 1) := by
  exact ⟨by omega, by omega⟩
