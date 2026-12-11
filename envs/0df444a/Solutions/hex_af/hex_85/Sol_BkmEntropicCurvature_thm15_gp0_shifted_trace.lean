-- Prove2me | solution 1 for BkmEntropicCurvature.thm15_gp0_shifted_trace
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:20:48.431826+00:00
-- url     : https://prove2.me/submissions/5e9472d7-71aa-4060-bee2-8049f9cd6bec

theorem solution (h Om : Int) :
    let s2 := h * h + 4 * Om * Om
    (2 * h * (2 * Om * Om + h * h) - h * s2) + (h * (8 * Om * Om + h * h) - h * s2) = h * s2 := by
  grind
