-- Prove2me | solution 1 for CanonicalStiefelLieSync.su4_cubic_saddle_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:24:47.126769+00:00
-- url     : https://prove2.me/submissions/38ab6164-32c9-439e-a5b6-be4d090367b4

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution :
    (3 + (-1) + (-1) + (-1) = (0 : Int)) ∧
    (3 * 3 + (-1) * (-1) + (-1) * (-1) + (-1) * (-1) = (12 : Int)) ∧
    (3 * 3 * 3 + (-1) * (-1) * (-1) + (-1) * (-1) * (-1) + (-1) * (-1) * (-1) = (24 : Int)) ∧
    ((-1 - 0) ^ 3 + (-2 - (-1)) ^ 3 + (0 - (-2)) ^ 3 + (0 - 0) ^ 3 = (6 : Int)) := by
  decide
