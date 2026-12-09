-- Prove2me | solution 1 for CanonicalStiefelLieSync.natCmp_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:16:46.454926+00:00
-- url     : https://prove2.me/submissions/ff8551b6-cd23-4c29-9cfe-0b5444bbf0ae

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution : ∀ a b : Nat, natCmp a b = .eq → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (solution a b h)
