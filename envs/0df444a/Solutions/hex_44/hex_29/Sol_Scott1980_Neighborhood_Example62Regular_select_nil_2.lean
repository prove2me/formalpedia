-- Prove2me | solution 2 for Scott1980.Neighborhood.Example62Regular.select_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:39.076854+00:00
-- url     : https://prove2.me/submissions/f16fa6ef-8793-4c87-b28a-f33b33dadb85

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
theorem solution (a : Tree n) : select a [] = a := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
