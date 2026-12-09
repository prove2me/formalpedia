-- Prove2me | solution 1 for CanonicalStiefelLieSync.expr4_norm_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:19:50.771718+00:00
-- url     : https://prove2.me/submissions/da846bf1-aff5-4449-9390-94fd22542ea7

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_92.hex_93.Thm_CanonicalStiefelLieSync_polyEval_add
import Theorems.hex_93.hex_b5.Thm_CanonicalStiefelLieSync_polyEval_cons
import Theorems.hex_79.hex_68.Thm_CanonicalStiefelLieSync_polyEval_mul
import Theorems.hex_c4.hex_e6.Thm_CanonicalStiefelLieSync_polyEval_neg

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (e : Expr4) (x0 x1 x2 x3 : Int) :
    polyEval e.norm x0 x1 x2 x3 = e.eval x0 x1 x2 x3 := by
  induction e with
  | const c => simp [Expr4.norm, Expr4.eval, polyEval_cons, polyEval, monEval]
  | v0 => simp [Expr4.norm, Expr4.eval, polyEval, monEval, Int.pow_one]
  | v1 => simp [Expr4.norm, Expr4.eval, polyEval, monEval, Int.pow_one]
  | v2 => simp [Expr4.norm, Expr4.eval, polyEval, monEval, Int.pow_one]
  | v3 => simp [Expr4.norm, Expr4.eval, polyEval, monEval, Int.pow_one]
  | add a b iha ihb => simp [Expr4.norm, Expr4.eval, polyEval_add, iha, ihb]
  | sub a b iha ihb =>
    simp only [Expr4.norm, Expr4.eval, polyEval_add, polyEval_neg, iha, ihb]
    exact Int.sub_eq_add_neg.symm
  | neg a iha => simp [Expr4.norm, Expr4.eval, polyEval_neg, iha]
  | mul a b iha ihb => simp [Expr4.norm, Expr4.eval, polyEval_mul, iha, ihb]
