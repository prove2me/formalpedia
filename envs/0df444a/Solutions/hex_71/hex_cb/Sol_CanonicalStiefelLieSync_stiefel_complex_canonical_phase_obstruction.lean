-- Prove2me | solution 1 for CanonicalStiefelLieSync.stiefel_complex_canonical_phase_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:22:28.034351+00:00
-- url     : https://prove2.me/submissions/4b05a4e0-b68d-46fe-879c-be4eb2abe4a8

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_59.hex_1e.Thm_CanonicalStiefelLieSync_expr4_eq_of_norm

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (d r c M : Int) :
    4 * (d - r) * (M * (r * (M - c))) + 4 * ((r * (M - c)) * (r * (M - c))) -
      4 * ((r * r) * (M * M - c * c)) =
    4 * r * (M - c) * ((d - r) * M - 2 * r * c) :=
  expr4_eq_of_norm stC_phase_lhs stC_phase_rhs rfl d r c M
