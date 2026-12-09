-- Prove2me | solution 1 for QuantumDivergenceSynchronization.hurwitz_dyson_beta_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:42:37.073086+00:00
-- url     : https://prove2.me/submissions/f922b891-40a1-4b82-9e3d-779b37e46b6b

theorem solution (S Q : Int) (hS : 0 < S) (hQ : 0 ≤ Q) :
    0 < 4 * 2 * S + 4 * (2 - 2) * Q ∧
    0 < 4 * 4 * S + 4 * (4 - 2) * Q ∧
    4 * (1 - 2) = -4 :=
  ⟨by omega, by omega, rfl⟩
