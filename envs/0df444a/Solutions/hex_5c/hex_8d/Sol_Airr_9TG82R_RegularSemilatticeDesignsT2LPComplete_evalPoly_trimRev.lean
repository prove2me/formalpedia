-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_trimRev
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:18:38.878101+00:00
-- url     : https://prove2.me/submissions/c6b13a4f-2992-4bee-9b8a-7cfa1d78899f

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_0a.hex_df.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_append_zero

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (r : List Int) (x : Int) :
    evalPoly (polyTrimRev r).reverse x = evalPoly r.reverse x := by
  induction r with
  | nil => rfl
  | cons a p ih =>
    cases a with
    | ofNat n =>
      cases n with
      | zero =>
        change evalPoly (polyTrimRev p).reverse x = evalPoly ((0 : Int) :: p).reverse x
        rw [List.reverse_cons, evalPoly_append_zero, ih]
      | succ m => rfl
    | negSucc n => rfl
