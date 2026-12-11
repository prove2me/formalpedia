-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm27_n2_global_mlsi_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:42:16.546767+00:00
-- url     : https://prove2.me/submissions/e15706ac-638a-4889-a430-79d0bf619dd2

theorem solution (p0 p1 D : Int) (hsum : p0 + p1 = 2 * D) (hp0 : p0 = D) :
    p1 = D /\ p0 = p1 := by
  omega
