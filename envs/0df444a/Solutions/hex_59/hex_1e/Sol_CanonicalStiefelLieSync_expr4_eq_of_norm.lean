-- Prove2me | solution 1 for CanonicalStiefelLieSync.expr4_eq_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:20:07.716136+00:00
-- url     : https://prove2.me/submissions/0133c1c4-7199-43b5-b018-c029d10904d5

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_b4.hex_3c.Thm_CanonicalStiefelLieSync_expr4_norm_sound

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (a b : Expr4) (h : a.norm = b.norm) (x0 x1 x2 x3 : Int) :
    a.eval x0 x1 x2 x3 = b.eval x0 x1 x2 x3 := by
  rw [← expr4_norm_sound a, ← expr4_norm_sound b, h]
