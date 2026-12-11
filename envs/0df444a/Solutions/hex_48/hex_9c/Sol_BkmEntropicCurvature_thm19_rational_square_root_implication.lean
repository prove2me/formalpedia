-- Prove2me | solution 1 for BkmEntropicCurvature.thm19_rational_square_root_implication
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:21:44.808854+00:00
-- url     : https://prove2.me/submissions/29b27a19-b5d8-491c-a434-df656e3798d5

theorem solution (a b : Int) (ha : a >= 0) (hb : b > 0)
    (hsq : a * a < b * b) : a < b := by
  by_cases h : a < b
  · exact h
  · have hge : a >= b := by omega
    have hmul : a * a >= b * b := Int.mul_le_mul hge hge (by omega) ha
    omega
