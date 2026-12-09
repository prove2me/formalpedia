-- Prove2me | solution 1 for CanonicalStiefelLieSync.polyEval_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:18:21.862925+00:00
-- url     : https://prove2.me/submissions/17ec36a9-8e26-411c-b1e0-cfab990183ea

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_93.hex_b5.Thm_CanonicalStiefelLieSync_polyEval_cons

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (k : Int) (p : Poly4) (x0 x1 x2 x3 : Int) :
    polyEval (polyScale k p) x0 x1 x2 x3 = k * polyEval p x0 x1 x2 x3 := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [polyScale, polyEval_cons, polyEval, ih]
    rw [Int.mul_add, Int.mul_assoc]
