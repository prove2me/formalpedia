-- Prove2me | solution 1 for BkmEntropicCurvature.thm14_gp0_rotated_generator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:20:37.104633+00:00
-- url     : https://prove2.me/submissions/197c2dc3-1f28-44fd-9111-558807c31322

theorem solution (h Om : Int) :
    let g1 := 2 * h
    let g2 := h
    (g2 * (4 * Om * Om + g1 * g2) = 2 * h * (2 * Om * Om + h * h)) /\
    (4 * Om * Om * g1 + g2 * g2 * g2 = h * (8 * Om * Om + h * h)) /\
    (2 * Om * (-4 * Om * Om + g1 * g2 - 2 * g2 * g2) = -8 * Om * Om * Om) /\
    (2 * Om * (4 * Om * Om + g1 * g2) = 4 * Om * (2 * Om * Om + h * h)) := by
  refine ⟨by grind, by grind, by grind, by grind⟩
