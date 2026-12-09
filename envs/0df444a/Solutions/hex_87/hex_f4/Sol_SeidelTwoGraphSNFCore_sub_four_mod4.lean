-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.sub_four_mod4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:53:22.007391+00:00
-- url     : https://prove2.me/submissions/8244dc7d-6df9-486c-855e-04d3823cd749

theorem solution (Q E : Nat) (h : Q ≥ 4 * E) :
    (Q - 4 * E) % 4 = Q % 4 := by
  omega
