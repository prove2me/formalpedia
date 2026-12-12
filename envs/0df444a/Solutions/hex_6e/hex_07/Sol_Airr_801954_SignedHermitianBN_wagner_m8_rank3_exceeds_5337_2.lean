-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.wagner_m8_rank3_exceeds_5337
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:11:39.977111+00:00
-- url     : https://prove2.me/submissions/6a0df628-ae3f-4cc0-9865-189e47be2ffb

theorem solution :
    let lhs : Int := 25 * 10000 ^ 2 - (16 * 5337 - 7 * 10000) ^ 2
    512 * (10000 : Int) ^ 4 < lhs ^ 2 := by decide
