-- Prove2me | solution 1 for BiasedGraphLorentzianWall.h22_z3_isolated_rs_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:02:11.377233+00:00
-- url     : https://prove2.me/submissions/c0196846-4a5c-4e2c-8ac4-3283354ab688

theorem solution (a d : Int) :
    8 * a * a * (a - 3 * d) * (a - 3 * d) * (a - 3 * d) * (4 * (3 * d - a) + 2 * (a - 3 * d))
    = -(16 * a * a * (3 * d - a) * (3 * d - a) * (3 * d - a) * (3 * d - a)) := by
  grind
