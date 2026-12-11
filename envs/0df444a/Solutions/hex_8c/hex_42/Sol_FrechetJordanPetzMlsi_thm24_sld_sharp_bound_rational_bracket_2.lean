-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm24_sld_sharp_bound_rational_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:41:37.423598+00:00
-- url     : https://prove2.me/submissions/cbd2f34c-7d84-415a-8d18-9741a9ce1e5a

theorem solution :
    (3 * 577 * 577 < (1000 * 1000 : Int)) /\ ((1000 * 1000 : Int) < 3 * 578 * 578) /\
    (1000 - 578 = (422 : Int)) /\ (1000 - 577 = (423 : Int)) := by
  decide
