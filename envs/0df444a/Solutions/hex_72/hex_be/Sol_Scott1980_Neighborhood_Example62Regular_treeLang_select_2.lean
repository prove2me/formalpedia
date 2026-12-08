-- Prove2me | solution 2 for Scott1980.Neighborhood.Example62Regular.treeLang_select
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:15:01.266338+00:00
-- url     : https://prove2.me/submissions/b6a18dff-27f5-493a-8666-8308a54cbda9

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
theorem solution (a : Tree n) (σ : List (Fin n)) :
    treeLang (select a σ) = (treeLang a).leftQuotient σ := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
