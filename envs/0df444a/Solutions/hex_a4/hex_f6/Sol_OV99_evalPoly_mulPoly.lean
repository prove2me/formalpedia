-- Prove2me | solution 1 for OV99.evalPoly_mulPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:56:01.550192+00:00
-- url     : https://prove2.me/submissions/f1157f6f-1195-4fc9-af26-1f6beb5bf357

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_a0.hex_14.Thm_OV99_evalPoly_addPoly
import Theorems.hex_f8.hex_5d.Thm_OV99_evalPoly_scalePoly

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (env : Nat → Int) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [mulPoly, evalPoly, evalPoly_addPoly, evalPoly_scalePoly, ih, Int.add_mul]
