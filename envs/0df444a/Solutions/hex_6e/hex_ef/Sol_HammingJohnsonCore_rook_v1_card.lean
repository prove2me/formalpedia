-- Prove2me | solution 1 for HammingJohnsonCore.rook_v1_card
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:32:41.008017+00:00
-- url     : https://prove2.me/submissions/6923e8c1-cfb3-491c-9a93-8a1eb2f90254

theorem solution (q : Nat) (hq : 4 ≤ q) :
    2 + (q - 3) + 2 + (q - 2) = 2 * q - 1 := by
  omega
