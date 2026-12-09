-- Prove2me | solution 1 for CanonicalStiefelLieSync.stiefel_canonical_master_beta1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:20:24.688641+00:00
-- url     : https://prove2.me/submissions/1328ac18-c731-4c5a-96c2-15f19bd4f7f7

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_59.hex_1e.Thm_CanonicalStiefelLieSync_expr4_eq_of_norm

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (d r C M : Int) :
    (2 * d + 2 * r - 4) * (M * (r * M - C)) - 2 * ((r * M) * (r * M) - C * C) =
    2 * (d - r - 2) * (M * (r * M - C)) + 2 * ((r * M - C) * (r * M - C)) :=
  expr4_eq_of_norm stR_lhs stR_rhs rfl d r C M
