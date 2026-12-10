-- Prove2me | solution 1 for BiasedGraphLorentzianWall.simplex_squared_edge_length_eq_wall
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:00:53.019085+00:00
-- url     : https://prove2.me/submissions/ad04931f-7061-496c-993e-bf7ce55acbb6

theorem solution (r : Int) :
    (r - 1) * 2 - 2 * (-1) = 2 * r := by
  omega
