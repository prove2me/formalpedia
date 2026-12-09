-- Prove2me | solution 2 for Airr_9TJVTH.ym222_d4_geometric_boost_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:01:27.072148+00:00
-- url     : https://prove2.me/submissions/43ee70c7-c12e-48e2-b63e-f0ead282b65d

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH
import Theorems.hex_62.hex_29.Thm_Airr_9TJVTH_lt_add_succ_z

open Airr_9TJVTH

theorem solution :
    (23094 * 23094 * 3 < 16 * 10000 * 10000) ∧
    (17320 * 17320 < 3 * 10000 * 10000) ∧
    (4 < 6) :=
  ⟨lt_add_succ_z (23094 * 23094 * 3) 1491,
   lt_add_succ_z (17320 * 17320) 17599,
   lt_add_succ_z 4 1⟩
