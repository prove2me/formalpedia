-- Prove2me | solution 1 for LiebMarcus.thm_mixed_packing_exact_at_2_and_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:39:46.373194+00:00
-- url     : https://prove2.me/submissions/3ec9f750-7e7a-474a-b12a-3fe723d6141b

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution :
    ((2 * 2) / 3) * 2 = 2 * (2 - 1) ∧ ((2 * 3) / 3) * 3 = 3 * (3 - 1) := by decide
