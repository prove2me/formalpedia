-- Prove2me | solution 1 for CanonicalStiefelLieSync.polyEval_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:19:28.724676+00:00
-- url     : https://prove2.me/submissions/c5056b3c-4368-4aba-a1d5-139b09aa2106

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_92.hex_93.Thm_CanonicalStiefelLieSync_polyEval_add
import Theorems.hex_47.hex_a8.Thm_CanonicalStiefelLieSync_polyEval_mulMon

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (p q : Poly4) (x0 x1 x2 x3 : Int) :
    polyEval (polyMul p q) x0 x1 x2 x3 = polyEval p x0 x1 x2 x3 * polyEval q x0 x1 x2 x3 := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [polyMul, polyEval_add, polyEval_mulMon, polyEval, ih, Int.add_mul]
