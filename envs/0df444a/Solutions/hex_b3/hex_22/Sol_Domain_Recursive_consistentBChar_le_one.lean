-- Prove2me | solution 1 for Domain.Recursive.consistentBChar_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:56:44.650509+00:00
-- url     : https://prove2.me/submissions/e72468cb-3bfb-4a18-aad3-27d35a6690d8

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Theorems.hex_6d.hex_af.Thm_Domain_Recursive_decideNonemptyBChar_le_one

set_option autoImplicit true
open Domain Domain.Recursive
open Scott1980.Neighborhood Exercise722
namespace Domain.Recursive
theorem _root_.solution (fuel c1 c2 : ℕ) : consistentBChar fuel c1 c2 ≤ 1 :=
  decideNonemptyBChar_le_one _ _
end Domain.Recursive
