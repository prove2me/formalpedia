-- Prove2me | solution 1 for Scott1980.Neighborhood.atomUEmpty_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:13:48.924018+00:00
-- url     : https://prove2.me/submissions/7305286d-a1f0-4dba-b409-4c5ebb3bdf6b

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Theorems.hex_ec.hex_38.Thm_Scott1980_Neighborhood_atomUEmpty_eq_one_iff_genAtom
import Theorems.hex_00.hex_b3.Thm_Scott1980_Neighborhood_genAtom_succ_subset

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution {n k : ℕ} (h : atomUEmpty P n k = 1) : atomUEmpty P (n + 1) k = 1 := by
  rw [atomUEmpty_eq_one_iff_genAtom] at h ⊢
  exact Set.subset_eq_empty (genAtom_succ_subset P k n) h
end Scott1980.Neighborhood
