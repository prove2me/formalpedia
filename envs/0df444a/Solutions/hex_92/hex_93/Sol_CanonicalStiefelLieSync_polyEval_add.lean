-- Prove2me | solution 1 for CanonicalStiefelLieSync.polyEval_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:18:05.130411+00:00
-- url     : https://prove2.me/submissions/8a081b66-62a5-481d-a453-549a9a1c8b4a

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_23.hex_94.Thm_CanonicalStiefelLieSync_polyEval_insert

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (p q : Poly4) (x0 x1 x2 x3 : Int) :
    polyEval (polyAdd p q) x0 x1 x2 x3 = polyEval p x0 x1 x2 x3 + polyEval q x0 x1 x2 x3 := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [polyAdd, polyEval, ih, polyEval_insert]
    rw [← Int.add_assoc, Int.add_comm (polyEval tl x0 x1 x2 x3), Int.add_assoc]
