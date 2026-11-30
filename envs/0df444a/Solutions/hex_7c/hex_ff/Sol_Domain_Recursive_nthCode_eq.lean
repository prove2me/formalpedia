-- Prove2me | solution 1 for Domain.Recursive.nthCode_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:23.114858+00:00
-- url     : https://prove2.me/submissions/6bf86d69-dc9d-45d3-97a5-43c281159629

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
import Theorems.hex_1f.hex_a2.Thm_P2M_Domain_Recursive_foldCode_eq__b041ea14caa0
import Theorems.hex_d3.hex_51.Thm_Domain_Recursive_nthCode_foldl

set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
theorem _root_.solution (c i d : ℕ) : nthCode c i d = (decodeList c).getD i d := by
  unfold nthCode
  rw [foldCode_eq']
  have h := nthCode_foldl i (decodeList c) 0 d
  rw [if_neg (Nat.not_lt_zero i), Nat.sub_zero] at h
  exact h
end Domain.Recursive
