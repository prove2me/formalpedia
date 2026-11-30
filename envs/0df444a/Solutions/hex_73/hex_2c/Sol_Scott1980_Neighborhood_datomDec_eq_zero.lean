-- Prove2me | solution 1 for Scott1980.Neighborhood.datomDec_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:04:47.349134+00:00
-- url     : https://prove2.me/submissions/070edb45-dee1-4a02-9a24-23034b72aae2

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Theorems.hex_00.hex_7d.Thm_Scott1980_Neighborhood_datomDec_spec
import Theorems.hex_cb.hex_44.Thm_Scott1980_Neighborhood_datomDec_le_one

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution (posC negC : ℕ) (h : DAtom (P0 P) (decodeList posC) (decodeList negC) ≠ ∅) :
    datomDec P (Nat.pair posC negC) = 0 := by
  have hle := datomDec_le_one P (Nat.pair posC negC)
  have hne : datomDec P (Nat.pair posC negC) ≠ 1 := fun he => h ((datomDec_spec P posC negC).mp he)
  omega
end Scott1980.Neighborhood
