-- Prove2me | solution 1 for BiasedGraphLorentzianWall.lorentzian_wall_strictly_decreasing_above_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:59:51.042669+00:00
-- url     : https://prove2.me/submissions/552dd14d-30e1-40a8-ab93-4b13b93c177f

theorem solution (r : Int) (hr : r ≥ 2) :
    2 * (r + 1) * (r - 1) < 2 * r * r ∧ 2 * r > 2 * (r - 1) := by
  have _ := hr
  constructor
  · have h : 2 * (r + 1) * (r - 1) = 2 * r * r - 2 := by grind
    omega
  · omega
