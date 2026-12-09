-- Prove2me | solution 1 for CanonicalStiefelLieSync.su4_nine_term_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:23:51.24226+00:00
-- url     : https://prove2.me/submissions/a6313be8-893b-43d6-bc11-8861bf0816df

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_59.hex_1e.Thm_CanonicalStiefelLieSync_expr4_eq_of_norm

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (x y z M : Int) :
    2 * (6 * (M * M * (M * M)) * (x * x + y * y + z * z)
       - 4 * (M * M) * (x * x * (y * y) + y * y * (z * z) + z * z * (x * x))
       - 15 * (M * M * M) * (x * y * z)
       + 9 * (x * x * (y * y) * (z * z))) =
    5 * (((M * M * x - M * (y * z)) * (M * M * x - M * (y * z))
        + (M * M * y - M * (z * x)) * (M * M * y - M * (z * x)))
        + (M * M * z - M * (x * y)) * (M * M * z - M * (x * y)))
    + 7 * ((x * x * ((M * M - y * y) * (M * M - z * z))
          + y * y * ((M * M - z * z) * (M * M - x * x)))
          + z * z * ((M * M - x * x) * (M * M - y * y)))
    + ((x * x * (y * y) * (M * M - z * z)
      + y * y * (z * z) * (M * M - x * x))
      + z * z * (x * x) * (M * M - y * y)) :=
  expr4_eq_of_norm su4_poly_lhs su4_poly_rhs rfl x y z M
