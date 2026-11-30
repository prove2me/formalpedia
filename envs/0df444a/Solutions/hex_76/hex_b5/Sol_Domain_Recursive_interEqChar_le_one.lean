-- Prove2me | solution 1 for Domain.Recursive.interEqChar_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:59:17.531159+00:00
-- url     : https://prove2.me/submissions/548de26c-c114-4d9b-b104-325b93340ed7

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
import Theorems.hex_95.hex_b6.Thm_Domain_Recursive_mulBit_le_one
import Theorems.hex_fd.hex_8b.Thm_Domain_Recursive_subsetBChar_le_one

set_option autoImplicit true
open Domain Domain.Recursive
open Scott1980.Neighborhood Exercise722
namespace Domain.Recursive
theorem _root_.solution (fuel c1 c2 : ℕ) : interEqChar fuel c1 c2 ≤ 1 := by
  unfold interEqChar; exact mulBit_le_one (subsetBChar_le_one _ _ _) (subsetBChar_le_one _ _ _)
end Domain.Recursive
