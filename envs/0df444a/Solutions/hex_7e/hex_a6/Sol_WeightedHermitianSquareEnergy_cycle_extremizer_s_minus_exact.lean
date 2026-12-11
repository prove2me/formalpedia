-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.cycle_extremizer_s_minus_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:54:55.343036+00:00
-- url     : https://prove2.me/submissions/beadb9e5-44ab-42ab-92fd-eda0963b70ae

theorem solution (n : Int) (hn : 3 <= n) :
    9 * (2 * n) = 3 * (6 * n) ∧ 6 * n <= 4 * (n * n) ∧ 2 * (n - 1) < 2 * n := by
  have hq : 3 * n <= n * n := Int.mul_le_mul_of_nonneg_right hn (by omega)
  exact ⟨by omega, by omega, by omega⟩
