-- Prove2me | solution 1 for Domain.Recursive.decideNonemptyBChar_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:53:14.519445+00:00
-- url     : https://prove2.me/submissions/af7af3ee-16aa-41bb-a708-6dda264ea116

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
import Theorems.hex_65.hex_7e.Thm_Domain_Recursive_bExistsFn_le_one

set_option autoImplicit true
open Domain Domain.Recursive
open Scott1980.Neighborhood Exercise722
namespace Domain.Recursive
theorem _root_.solution (fuel c_e : ℕ) : decideNonemptyBChar fuel c_e ≤ 1 :=
  bExistsFn_le_one _ _ _
end Domain.Recursive
