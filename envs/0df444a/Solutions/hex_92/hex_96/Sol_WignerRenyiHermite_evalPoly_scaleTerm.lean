-- Prove2me | solution 1 for WignerRenyiHermite.evalPoly_scaleTerm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:27:07.259454+00:00
-- url     : https://prove2.me/submissions/f58baf37-7981-4a7d-9ed7-faad8f915a4e

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_46.hex_f8.Thm_WignerRenyiHermite_evalMon_mulMon
import Theorems.hex_5e.hex_3c.Thm_WignerRenyiHermite_evalPoly_insertTerm
import Theorems.hex_f2.hex_14.Thm_WignerRenyiHermite_mul4_swap
import Theorems.hex_ed.hex_0d.Thm_WignerRenyiHermite_zEval_zMul
import Theorems.hex_07.hex_58.Thm_WignerRenyiHermite_zEval_zNorm

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (env : Nat → Int) (m : Mon) (c : ZPair) (q : Poly) :
    evalPoly env (scaleTerm m c q) = (zEval c * evalMon env m) * evalPoly env q := by
  induction q with
  | nil => simp [scaleTerm, evalPoly]
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [scaleTerm, evalPoly_insertTerm, evalMon_mulMon, zEval_zNorm, zEval_zMul, ih, evalPoly, Int.mul_add]
    have hterm : zEval c * zEval c2 * (evalMon env m * evalMon env m2) = zEval c * evalMon env m * (zEval c2 * evalMon env m2) :=
      mul4_swap (zEval c) (evalMon env m) (zEval c2) (evalMon env m2)
    omega
