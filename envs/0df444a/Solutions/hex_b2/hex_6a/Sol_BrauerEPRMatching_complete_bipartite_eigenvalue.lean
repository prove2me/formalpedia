-- Prove2me | solution 1 for BrauerEPRMatching.complete_bipartite_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:58:00.179701+00:00
-- url     : https://prove2.me/submissions/d7de1c23-162a-4ce0-9093-45a1641d6f56

theorem solution (a b d : Int) :
    a * (d + (b - a) + (a - 1)) = a * b + (d - 1) * a := by
  have h1 : d + (b - a) + (a - 1) = b + (d - 1) := by omega
  rw [h1, Int.mul_add, Int.mul_comm a (d - 1)]
