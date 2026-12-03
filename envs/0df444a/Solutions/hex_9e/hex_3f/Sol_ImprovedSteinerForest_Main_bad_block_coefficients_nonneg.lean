-- Prove2me | solution 1 for ImprovedSteinerForest.Main.bad_block_coefficients_nonneg
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:39:41.051602+00:00
-- url     : https://prove2.me/submissions/5f04db35-4283-4b65-b9b3-fb1439e5ae80
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
import Theorems.hex_33.hex_7a.Thm_ImprovedSteinerForest_Main_large_block_coefficients_nonneg
import Theorems.hex_28.hex_ec.Thm_ImprovedSteinerForest_Main_bad_block_coefficients_finite
import Lean.Elab.Tactic.Omega

open ImprovedSteinerForest.Main.Certificate

theorem solution (n : ℕ) (hn : 2 ≤ n) : 0 ≤ cB n := by
  by_cases hmax : n ≤ 162
  · exact ImprovedSteinerForest.Main.bad_block_coefficients_finite n hn hmax
  · exact ImprovedSteinerForest.Main.large_block_coefficients_nonneg.2 n (by omega)
