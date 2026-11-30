-- Prove2me | solution 1 for P2M_Domain_Recursive_RecDecidable__re_27223779b715
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:07.700129+00:00
-- url     : https://prove2.me/submissions/bcf959eb-c21d-4e75-946a-782faba92176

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
import Theorems.hex_44.hex_36.Thm_Domain_Recursive_RecDecidable_re

set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
namespace RecDecidable₂
theorem _root_.solution {r : ℕ → ℕ → Prop} (hr : RecDecidable₂ r) : REPred₂ r :=
  RecDecidable.re hr
end RecDecidable₂
end Domain.Recursive
