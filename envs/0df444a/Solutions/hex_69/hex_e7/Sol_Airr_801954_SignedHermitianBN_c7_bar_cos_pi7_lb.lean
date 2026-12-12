-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.c7_bar_cos_pi7_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:07:03.178397+00:00
-- url     : https://prove2.me/submissions/50b7dc79-a5d8-453c-9417-74bdefcd6f5e

theorem solution :
    8 * (9009 : Int) ^ 3 - 4 * 9009 ^ 2 * 10000 - 4 * 9009 * 10000 ^ 2 + 10000 ^ 3 < 0 := by decide
