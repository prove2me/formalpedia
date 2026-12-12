-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_dir1_refutes_11_10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:01:43.692279+00:00
-- url     : https://prove2.me/submissions/4b54751c-ddbd-4465-9c3d-6d0c2ddf2d79

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution :
    (610343 : Nat) ^ 10 ≤ 42 ^ 11 * 10000 ^ 10 ∧
    (112115 : Nat) ^ 10 ≤ 9 ^ 11 * 10000 ^ 10 ∧
    2 * 3 ^ 11 * 10000 ^ 10 ≤ 35887 ^ 10 ∧
    2 * 21 ^ 11 * 10000 ^ 10 ≤ 305172 ^ 10 ∧
    616 * 35887 + 22 * 305172 < 1 * 610343 + 252 * 112115 := by
  decide
