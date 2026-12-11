-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.edge_coupling_cs_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:51:27.379779+00:00
-- url     : https://prove2.me/submissions/d840937f-26fb-4217-bf1f-221c5971a129

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (a b x y : Int) :
    a * b * ((x + y) * (x + y)) <=
      a * (a + b) * (x * x) + b * (a + b) * (y * y) := by
  nlinarith [sq_nonneg (a*x - b*y)]
