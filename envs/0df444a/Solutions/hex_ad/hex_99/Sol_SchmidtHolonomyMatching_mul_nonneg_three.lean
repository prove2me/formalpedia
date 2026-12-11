-- Prove2me | solution 1 for SchmidtHolonomyMatching.mul_nonneg_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:34:10.735505+00:00
-- url     : https://prove2.me/submissions/bbdcf0fb-7818-4ab7-9e02-08c0e96c47a1

theorem solution (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * b * c :=
  Int.mul_nonneg (Int.mul_nonneg ha hb) hc
