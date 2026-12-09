-- Prove2me | solution 1 for CanonicalStiefelLieSync.stiefel_canonical_real_so_failure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:20:58.214779+00:00
-- url     : https://prove2.me/submissions/ee0d323a-0f98-4bda-8b60-7e20ccd5daf3

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_59.hex_1e.Thm_CanonicalStiefelLieSync_expr4_eq_of_norm

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (r C M : Int)
    (h1 : 0 < r * M - C) (h2 : r * M - C < M) :
    2 * ((r + 1) - r - 2) * (M * (r * M - C)) + 2 * ((r * M - C) * (r * M - C)) < 0 := by
  have hlin : 2 * ((r + 1) - r - 2) = -2 := by omega
  rw [hlin]
  have hfact := expr4_eq_of_norm soFail_lhs soFail_rhs rfl r C M 0
  dsimp only [soFail_lhs, soFail_rhs, eC, eAdd, eSub, eMul, eSq, Expr4.eval] at hfact
  rw [hfact]
  have hneg : 0 < M - (r * M - C) := by omega
  have hprod := Int.mul_pos h1 hneg
  omega
