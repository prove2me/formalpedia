-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm08_petz_deficit_universal_range
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:37:54.070256+00:00
-- url     : https://prove2.me/submissions/d89817eb-2df3-469f-ad32-02609e1be40d

theorem solution (n d : Int) (hlo : -d <= n) (hhi : n <= 0) :
    0 <= d + n /\ d + n <= d /\ ((d + n = 0) <-> n = -d) /\ ((d + n = d) <-> n = 0) := by
  omega
