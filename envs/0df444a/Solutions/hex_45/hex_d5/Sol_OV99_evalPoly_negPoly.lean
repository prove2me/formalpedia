-- Prove2me | solution 1 for OV99.evalPoly_negPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:56:18.320533+00:00
-- url     : https://prove2.me/submissions/33295d73-6574-4b64-b757-53572cb4f969

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (env : Nat → Int) (p : Poly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [negPoly, evalPoly, ih, Int.neg_mul]
    omega
