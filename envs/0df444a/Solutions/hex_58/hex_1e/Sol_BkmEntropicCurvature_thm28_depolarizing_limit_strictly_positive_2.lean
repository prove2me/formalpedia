-- Prove2me | solution 2 for BkmEntropicCurvature.thm28_depolarizing_limit_strictly_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:24:09.801599+00:00
-- url     : https://prove2.me/submissions/4e7bfa64-b380-470e-9654-577e6362271b

theorem solution (N : Int) (hN : N >= 2) :
    (N * N + 2 > N * N) /\ (2 * N * N > 0) := by
  have hN2 : N * N >= 4 := by
    have := Int.mul_le_mul hN hN (by omega) (by omega)
    omega
  have h2N2 : 2 * N * N = 2 * (N * N) := by grind
  omega
