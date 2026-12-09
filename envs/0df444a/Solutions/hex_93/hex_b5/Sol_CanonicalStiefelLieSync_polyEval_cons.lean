-- Prove2me | solution 1 for CanonicalStiefelLieSync.polyEval_cons
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:17:37.297115+00:00
-- url     : https://prove2.me/submissions/6d1d2290-0e7e-4850-96f8-ab2bd5984a27

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (m : Mon4) (c : Int) (p : Poly4) (x0 x1 x2 x3 : Int) :
    polyEval (polyCons m c p) x0 x1 x2 x3 = c * monEval m x0 x1 x2 x3 + polyEval p x0 x1 x2 x3 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero =>
      change polyEval p x0 x1 x2 x3 = (0 : Int) * monEval m x0 x1 x2 x3 + polyEval p x0 x1 x2 x3
      simp
    | succ k => rfl
  | negSucc k => rfl
