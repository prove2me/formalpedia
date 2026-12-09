-- Prove2me | solution 1 for CanonicalStiefelLieSync.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:17:20.547907+00:00
-- url     : https://prove2.me/submissions/7f013890-79f1-4820-9ab6-bc2940204962

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (a : Int) : 0 ≤ a * a := by
  cases Decidable.em (0 ≤ a) with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by omega
    have hp := Int.mul_nonneg hn hn
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega
