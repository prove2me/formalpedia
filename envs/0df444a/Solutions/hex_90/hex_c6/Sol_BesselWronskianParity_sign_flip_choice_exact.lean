-- Prove2me | solution 1 for BesselWronskianParity.sign_flip_choice_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:04:37.116212+00:00
-- url     : https://prove2.me/submissions/62d05422-f32e-43e1-bd8c-01a996f23136

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution
    (c3 eps rho : Int)
    (hc3_lo : -rho < 4 * c3) (hc3_hi : 4 * c3 < rho)
    (heps_pos : 0 < eps) (heps_hi : 4 * eps < rho) :
    let hp := -c3 + eps
    let hm := -c3 - eps
    (-rho < 2 * hp ∧ 2 * hp < rho)
    ∧ (-rho < 2 * hm ∧ 2 * hm < rho)
    ∧ (c3 + hp = eps ∧ 0 < c3 + hp)
    ∧ (c3 + hm = -eps ∧ c3 + hm < 0) := by
  dsimp only
  omega
