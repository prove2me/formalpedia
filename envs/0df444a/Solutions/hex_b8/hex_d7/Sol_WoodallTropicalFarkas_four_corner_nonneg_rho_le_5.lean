-- Prove2me | solution 1 for WoodallTropicalFarkas.four_corner_nonneg_rho_le_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:50:30.318651+00:00
-- url     : https://prove2.me/submissions/6506463b-62a7-4eff-81e6-1be80469e5b9

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution
    (phi md1 md2 md3 md4 md5 slack rho : Int)
    (hid : 5 * phi = md1 + md2 + 2 * md3 + 2 * md4 + md5 - 2 * rho + slack)
    (h1 : md1 >= 1) (h2 : md2 >= 1) (h3 : md3 >= 1) (h4 : md4 >= 1) (h5 : md5 >= 1)
    (hsl : slack >= 0) :
    (rho <= 5 -> phi >= 0) /\ (rho <= 3 -> phi >= 1) := by
  constructor <;> intro hr <;> omega
