-- Prove2me | solution 2 for BkmEntropicCurvature.thm06_T1_eq_T2_condition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:18:49.225763+00:00
-- url     : https://prove2.me/submissions/5307e20c-825f-4e0d-8065-acbe746ff7cc

theorem solution (gd gu gp : Int) :
    (2 * (gd + gu) + 8 * gp = 4 * (gd + gu)) ↔ (4 * gp = gd + gu) := by
  omega
