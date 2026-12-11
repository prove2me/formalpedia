-- Prove2me | solution 1 for QuantumEpigenetics.T12_lower_branch_saddle_instability
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:01:48.730372+00:00
-- url     : https://prove2.me/submissions/87083cb6-14d9-4883-91cc-31ffe8f1ef40

theorem solution (p S d : Int)
    (hmid : 2 * p < S) (hlo : S < d * p) :
    0 < (S - 2 * p) * (d * p - S) := by
  exact Int.mul_pos (by omega) (by omega)
