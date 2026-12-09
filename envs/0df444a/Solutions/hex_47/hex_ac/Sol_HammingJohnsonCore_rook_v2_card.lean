-- Prove2me | solution 1 for HammingJohnsonCore.rook_v2_card
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:32:52.264659+00:00
-- url     : https://prove2.me/submissions/3e8fc51f-9385-411a-ac84-b011af83e394

theorem solution (q : Nat) (hq : 4 ≤ q) :
    2 + (q - 3) + 3 + (q - 3) = 2 * q - 1 := by
  omega
