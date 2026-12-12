-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.cubic_root_ub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:10:54.828901+00:00
-- url     : https://prove2.me/submissions/10aa8664-d926-4f48-ba80-74ec5b84581d

theorem solution :
    0 < 100 * (524480 : Int) ^ 3 - 36 * 524480 ^ 2 * 1000000 -
      524480 * 1000000 ^ 2 - 4 * 1000000 ^ 3 := by decide
