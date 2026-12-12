-- Prove2me | solution 1 for OV99.evalPoly_addPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:55:27.91567+00:00
-- url     : https://prove2.me/submissions/7a75802b-995b-4c19-8ff1-4f999160c576

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_2e.hex_7b.Thm_OV99_evalPoly_addTerm

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (env : Nat → Int) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [addPoly, evalPoly, evalPoly_addTerm, ih]
    omega
