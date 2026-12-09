-- Prove2me | solution 1 for WoodallTropicalFarkas.sharp_separation_tau3_rho6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:55:07.595752+00:00
-- url     : https://prove2.me/submissions/af78740f-62e4-4147-95b2-bcf3f6091797

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution :
    let a := (6 : Int); let b := (8 : Int); let k := (5 : Int); let rho := (6 : Int)
    (4 * a = 3 * b) /\
    (2 * a - (b + b - k) >= 1) /\
    (3 * k - 3 * rho = -3) := by
  decide
