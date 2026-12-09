-- Prove2me | solution 1 for CanonicalStiefelLieSync.polyEval_mulMon
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:19:12.129382+00:00
-- url     : https://prove2.me/submissions/c3b51666-d343-404d-8a3f-9fb7a5aba88c

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_8a.hex_cb.Thm_CanonicalStiefelLieSync_monEval_mul
import Theorems.hex_23.hex_94.Thm_CanonicalStiefelLieSync_polyEval_insert

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (m : Mon4) (c : Int) (p : Poly4) (x0 x1 x2 x3 : Int) :
    polyEval (polyMulMon m c p) x0 x1 x2 x3 = (c * monEval m x0 x1 x2 x3) * polyEval p x0 x1 x2 x3 := by
  induction p with
  | nil => simp [polyMulMon, polyEval]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [polyMulMon, polyEval_insert, polyEval, ih, monEval_mul]
    rw [Int.mul_add]
    have hterm : (c * c') * (monEval m x0 x1 x2 x3 * monEval m' x0 x1 x2 x3) =
        c * monEval m x0 x1 x2 x3 * (c' * monEval m' x0 x1 x2 x3) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c', Int.mul_comm c' (monEval m x0 x1 x2 x3),
          Int.mul_assoc (monEval m x0 x1 x2 x3), ← Int.mul_assoc]
    rw [hterm]
