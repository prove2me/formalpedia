-- Prove2me | solution 1 for FiniteFreeAnticommutator.mul_nonneg_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:37:39.196829+00:00
-- url     : https://prove2.me/submissions/8662441f-056c-4d6b-afe2-bf9cc42b4493

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
