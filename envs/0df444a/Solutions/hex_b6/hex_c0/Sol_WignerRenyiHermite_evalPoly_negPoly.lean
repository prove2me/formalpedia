-- Prove2me | solution 1 for WignerRenyiHermite.evalPoly_negPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:26:50.28181+00:00
-- url     : https://prove2.me/submissions/9dd33d59-ace5-4fdf-8231-090d90575057

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_8f.hex_12.Thm_WignerRenyiHermite_zEval_zNeg

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (env : Nat → Int) (p : Poly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [negPoly, evalPoly, ih, zEval_zNeg, Int.neg_mul]
    omega
