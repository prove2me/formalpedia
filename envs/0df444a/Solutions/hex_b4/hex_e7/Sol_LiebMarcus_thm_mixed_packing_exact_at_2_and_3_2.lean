-- Prove2me | solution 2 for LiebMarcus.thm_mixed_packing_exact_at_2_and_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:45:25.777845+00:00
-- url     : https://prove2.me/submissions/4e914701-9778-4320-a414-0607e5ac5378

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution :
    ((2 * 2) / 3) * 2 = 2 * (2 - 1) ∧ ((2 * 3) / 3) * 3 = 3 * (3 - 1) := by
  decide
