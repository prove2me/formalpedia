-- Prove2me | solution 1 for Domain.Recursive.rePred_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:37.60834+00:00
-- url     : https://prove2.me/submissions/ae3cc0fe-d1fc-43d9-aed2-a97a02571c3f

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
import Theorems.hex_89.hex_81.Thm_Domain_Recursive_recDecidable_of_forall
import Theorems.hex_44.hex_36.Thm_Domain_Recursive_RecDecidable_re
import Theorems.hex_73.hex_d8.Thm_P2M_Domain_Recursive_RecDecidable__re_27223779b715

set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
theorem _root_.solution {p : ℕ → Prop} (h : ∀ n, p n) : REPred p :=
  (recDecidable_of_forall h).re
end Domain.Recursive
