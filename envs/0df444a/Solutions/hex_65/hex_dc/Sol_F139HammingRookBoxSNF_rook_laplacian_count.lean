-- Prove2me | solution 1 for F139HammingRookBoxSNF.rook_laplacian_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:34:37.960854+00:00
-- url     : https://prove2.me/submissions/09abf393-6af6-4aa2-878c-49ca01ba09fd

theorem solution (m n : Int) :
    (m + n - 2) + (m * n - 2 * m - 2 * n + 5) + (m - 2) + (n - m) + (m - 2) + 1 = m * n := by
  omega
