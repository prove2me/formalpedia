-- Prove2me | solution 2 for Domain.Recursive.codeBound_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:54:11.077234+00:00
-- url     : https://prove2.me/submissions/24750274-6244-4254-9fcc-67c7f53770f1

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

set_option autoImplicit true
open Domain Domain.Recursive
open Scott1980.Neighborhood Exercise722
namespace Domain.Recursive
theorem _root_.solution (n : ℕ) : codeBound (n + 1) = Nat.pair 1 (codeBound n) + 1 := rfl
end Domain.Recursive
