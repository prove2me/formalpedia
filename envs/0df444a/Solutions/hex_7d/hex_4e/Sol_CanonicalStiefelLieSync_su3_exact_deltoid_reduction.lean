-- Prove2me | solution 1 for CanonicalStiefelLieSync.su3_exact_deltoid_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:23:17.851193+00:00
-- url     : https://prove2.me/submissions/b9b866b0-45c5-4dcf-9d3e-95b0126a8c9b

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_59.hex_1e.Thm_CanonicalStiefelLieSync_expr4_eq_of_norm

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (C S M : Int) :
    9 * ((3 * M - C) * (3 * M - C) - S * S) +
      (6 * (M * C) + 2 * (C * C) - 6 * (C * C - S * S - 2 * (M * C)) - 18 * (M * M)) =
    6 * (M * (3 * M - C)) + 5 * ((3 * M - C) * (3 * M - C)) - 3 * (S * S) :=
  expr4_eq_of_norm su3_lhs su3_rhs rfl C S M 0
