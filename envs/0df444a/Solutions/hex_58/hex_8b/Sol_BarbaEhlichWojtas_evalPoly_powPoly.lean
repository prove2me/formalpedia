-- Prove2me | solution 1 for BarbaEhlichWojtas.evalPoly_powPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:51:17.071908+00:00
-- url     : https://prove2.me/submissions/42235564-df10-4069-a2dc-7940c3f5b183

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_e1.hex_a1.Thm_BarbaEhlichWojtas_evalPoly_mulPoly
import Theorems.hex_db.hex_fe.Thm_BarbaEhlichWojtas_zEval_zOfNat

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (env : Nat → Int) (p : Poly) (n : Nat) :
    evalPoly env (powPoly p n) = (evalPoly env p) ^ n := by
  induction n with
  | zero => simp [powPoly, evalPoly, evalMon, monOne, zEval_zOfNat]
  | succ k ih => simp only [powPoly, evalPoly_mulPoly, ih, Int.pow_succ]
