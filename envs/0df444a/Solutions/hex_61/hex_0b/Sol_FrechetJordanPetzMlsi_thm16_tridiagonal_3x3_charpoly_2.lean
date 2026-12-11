-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm16_tridiagonal_3x3_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:39:40.458337+00:00
-- url     : https://prove2.me/submissions/12b700ef-0298-4223-85fd-a1dbc04050a6

theorem solution (lam b1 b2 : Int) :
    lam * (lam * lam - b2 * b2) - b1 * (b1 * lam) = lam * (lam * lam - (b1 * b1 + b2 * b2)) := by
  grind
