-- Prove2me | solution 1 for WignerRenyiHermite.evalPoly_mulPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:27:23.858953+00:00
-- url     : https://prove2.me/submissions/6df28ec8-2916-49ac-af69-b45ce75a28a7

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_d8.hex_38.Thm_WignerRenyiHermite_evalPoly_addPoly
import Theorems.hex_92.hex_96.Thm_WignerRenyiHermite_evalPoly_scaleTerm

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (env : Nat → Int) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulPoly, evalPoly_addPoly, evalPoly_scaleTerm, ih, evalPoly, Int.add_mul]
