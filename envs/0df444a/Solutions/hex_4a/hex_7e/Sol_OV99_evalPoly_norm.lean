-- Prove2me | solution 1 for OV99.evalPoly_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:56:29.678248+00:00
-- url     : https://prove2.me/submissions/3519d251-6589-4d7e-b4dd-08913adece89

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_a0.hex_14.Thm_OV99_evalPoly_addPoly
import Theorems.hex_2e.hex_7b.Thm_OV99_evalPoly_addTerm
import Theorems.hex_a4.hex_f6.Thm_OV99_evalPoly_mulPoly
import Theorems.hex_45.hex_d5.Thm_OV99_evalPoly_negPoly

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (env : Nat → Int) (e : RExpr) :
    evalPoly env e.norm = e.eval env := by
  induction e with
  | const c => simp [RExpr.norm, RExpr.eval, evalPoly_addTerm, evalMono, evalPoly]
  | var k => simp [RExpr.norm, RExpr.eval, evalPoly, evalMono]
  | add a b iha ihb => simp [RExpr.norm, RExpr.eval, evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
    simp only [RExpr.norm, RExpr.eval, evalPoly_addPoly, evalPoly_negPoly, iha, ihb]
    omega
  | neg a iha => simp [RExpr.norm, RExpr.eval, evalPoly_negPoly, iha]
  | mul a b iha ihb => simp [RExpr.norm, RExpr.eval, evalPoly_mulPoly, iha, ihb]
