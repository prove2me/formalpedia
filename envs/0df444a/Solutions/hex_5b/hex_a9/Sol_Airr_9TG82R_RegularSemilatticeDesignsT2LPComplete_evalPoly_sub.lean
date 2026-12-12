-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:17:48.899352+00:00
-- url     : https://prove2.me/submissions/8dc60912-4d06-468f-9a40-e677fe3d6b06

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_80.hex_e8.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_add
import Theorems.hex_c2.hex_ea.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_scale

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (p q : List Int) (x : Int) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  unfold polySub
  rw [evalPoly_add, evalPoly_scale]
  have h : (-1 : Int) * evalPoly q x = -evalPoly q x := by omega
  omega
