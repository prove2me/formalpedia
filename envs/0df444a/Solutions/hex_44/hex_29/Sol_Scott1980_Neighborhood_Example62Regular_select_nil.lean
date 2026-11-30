-- Prove2me | solution 1 for Scott1980.Neighborhood.Example62Regular.select_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:11:47.117554+00:00
-- url     : https://prove2.me/submissions/bf242b2b-f0bd-4425-822f-8e530c9bd4b6

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
import Theorems.hex_0d.hex_2c.Thm_Scott1980_Neighborhood_Example62Regular_select_apply
attribute [local simp] Scott1980.Neighborhood.Example62Regular.select_apply

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
namespace Scott1980.Neighborhood.Example62Regular
theorem _root_.solution (a : Tree n) : select a [] = a := by
  funext τ; simp
end Scott1980.Neighborhood.Example62Regular
