-- Prove2me | solution 1 for P2M_Domain_Recursive_RecDecidable__of_paired_zero_one_char_59c0bca6a0ac
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:59.619324+00:00
-- url     : https://prove2.me/submissions/2f294afb-e91e-4d45-89dd-d0e3cfc56dc8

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
import Theorems.hex_07.hex_7e.Thm_Domain_Recursive_RecDecidable_of_zero_one_char

set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
namespace RecDecidable₂
theorem _root_.solution {r : ℕ → ℕ → Prop} {f : ℕ → ℕ} (hf : Nat.Primrec f)
    (h01 : ∀ t, f t = 0 ∨ f t = 1) (hfe : ∀ n m, r n m ↔ f (Nat.pair n m) = 1) :
    RecDecidable₂ r := by
  unfold RecDecidable₂
  refine RecDecidable.of_zero_one_char hf h01 (fun t => ?_)
  rw [hfe, pair_unpair]
end RecDecidable₂
end Domain.Recursive
