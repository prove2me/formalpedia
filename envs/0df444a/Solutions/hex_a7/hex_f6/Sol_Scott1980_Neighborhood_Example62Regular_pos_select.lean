-- Prove2me | solution 1 for Scott1980.Neighborhood.Example62Regular.pos_select
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:27:51.874002+00:00
-- url     : https://prove2.me/submissions/22cef777-8410-44f6-874b-46270d68617b

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
import Theorems.hex_0d.hex_2c.Thm_Scott1980_Neighborhood_Example62Regular_select_apply
import Theorems.hex_44.hex_29.Thm_Scott1980_Neighborhood_Example62Regular_select_nil
attribute [local simp] Scott1980.Neighborhood.Example62Regular.select_apply
attribute [local simp] Scott1980.Neighborhood.Example62Regular.select_nil

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
namespace Scott1980.Neighborhood.Example62Regular
theorem _root_.solution (a : Tree n) (σ : List (Fin n)) : pos (select a σ) = a σ := by
  simp [pos]
end Scott1980.Neighborhood.Example62Regular
