-- Prove2me | solution 1 for Airr_9TJVTH.ym222_d4_geometric_boost_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:17:13.563907+00:00
-- url     : https://prove2.me/submissions/4407be37-d13f-4c77-85e4-c8ff13607587

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH

theorem solution :
    (23094 * 23094 * 3 < 16 * 10000 * 10000) ∧
    (17320 * 17320 < 3 * 10000 * 10000) ∧
    (4 < 6) := by decide
