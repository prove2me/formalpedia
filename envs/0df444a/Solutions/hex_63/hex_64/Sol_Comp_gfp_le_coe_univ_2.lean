-- Prove2me | solution 2 for Comp.gfp_le_coe_univ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:09.541171+00:00
-- url     : https://prove2.me/submissions/2a927221-15e6-45ed-a60a-865d5095fda3

import Definitions.hex_33.hex_e1.Def_Comp_Lattice
import Mathlib.Data.Fintype.Card
import Definitions.hex_6b.hex_ef.Def_Comp_FixLoop
set_option autoImplicit true
open Comp
variable {S : Type*} [DecidableEq S]
variable [Fintype S]
omit [DecidableEq S]
theorem solution (F : Set S →o Set S) : F.gfp ≤ (↑(Finset.univ : Finset S) : Set S) := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
