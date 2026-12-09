-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.conference_order_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:57:29.042873+00:00
-- url     : https://prove2.me/submissions/cc2aa0eb-b496-4310-bcd5-29fc1941e6ff

theorem solution (k : Nat) :
    ((4 * k + 1) + 1) % 2 = 0 := by
  omega
