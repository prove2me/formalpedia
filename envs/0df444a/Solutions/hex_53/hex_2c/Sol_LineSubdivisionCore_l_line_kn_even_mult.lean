-- Prove2me | solution 1 for LineSubdivisionCore.l_line_kn_even_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:46:01.938086+00:00
-- url     : https://prove2.me/submissions/7b6f6237-e6ed-455f-bd4c-79cd0e051715

theorem solution (n m : Nat) (hn : 6 ≤ n) (hm : 2 * n ≤ m) :
    (n - 2) + 2 + (m - 2 * n + 1) + (n - 2) + 1 = m := by
  omega
