-- Prove2me | solution 1 for LineSubdivisionCore.bipartite_line_decoupling_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:45:12.082916+00:00
-- url     : https://prove2.me/submissions/8f44032a-39f1-493f-aa76-9b0166c0a83a

theorem solution (m n : Nat) (h : 2 * (n - 1) ≤ m) :
    (m - 2 * (n - 1)) + 2 * (n - 1) = m := by
  omega
