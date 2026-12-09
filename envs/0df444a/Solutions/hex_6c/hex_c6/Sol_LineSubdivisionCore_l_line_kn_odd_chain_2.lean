-- Prove2me | solution 1 for LineSubdivisionCore.l_line_kn_odd_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:47:03.374553+00:00
-- url     : https://prove2.me/submissions/3776f136-4498-4ae9-a02d-ba0d08f614db

theorem solution (n : Nat) :
    (2 * (n - 1)) ∣ (2 * n * (n - 1)) := by
  refine ⟨n, ?_⟩
  calc
    2 * n * (n - 1) = 2 * (n - 1) * n := by rw [Nat.mul_right_comm]
