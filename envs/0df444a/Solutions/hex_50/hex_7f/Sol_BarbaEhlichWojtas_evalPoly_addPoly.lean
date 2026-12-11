-- Prove2me | solution 1 for BarbaEhlichWojtas.evalPoly_addPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:50:10.448568+00:00
-- url     : https://prove2.me/submissions/82d9a403-43a5-41d6-a990-6479cf6a10f5

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_41.hex_40.Thm_BarbaEhlichWojtas_evalPoly_insertTerm

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (env : Nat → Int) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [addPoly, evalPoly_insertTerm, ih, evalPoly]
    omega
