-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.coe_foldl_stepFin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:58.61296+00:00
-- url     : https://prove2.me/submissions/aee7bcf6-6edf-4f00-883e-fc56a491f681

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Theorems.hex_c2.hex_07.Thm_Scott1980_Neighborhood_Exercise722_coe_stepFin

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (e : SExpr) (w : List Bool) (S : Finset (autState e)) :
    (↑(w.foldl (stepFin e) S) : Set (autState e)) = (toNFA e).evalFrom ↑S w := by
  induction w generalizing S with
  | nil => rfl
  | cons c w ih =>
    show (↑(w.foldl (stepFin e) (stepFin e S c)) : Set (autState e)) = _
    rw [ih (stepFin e S c), NFA.evalFrom_cons, coe_stepFin e S c]
end Scott1980.Neighborhood.Exercise722
