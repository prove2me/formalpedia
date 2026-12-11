-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm22_petz_five_deficits_exact_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:41:09.465149+00:00
-- url     : https://prove2.me/submissions/dd4b9ac4-b4fe-4205-8fc0-0d4f5780fdf0

theorem solution :
    ((0 : Int) < 6) /\ ((6 : Int) < 8) /\ ((8 : Int) < 9) /\ ((9 : Int) < 12) /\
    (24 - 12 = (12 : Int)) /\ (24 - 9 = (15 : Int)) /\ (24 - 8 = (16 : Int)) /\ (24 - 6 = (18 : Int)) := by
  decide
