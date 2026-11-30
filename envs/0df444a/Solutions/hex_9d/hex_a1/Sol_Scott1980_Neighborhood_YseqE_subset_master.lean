-- Prove2me | solution 1 for Scott1980.Neighborhood.YseqE_subset_master
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:05.062471+00:00
-- url     : https://prove2.me/submissions/d495269c-dd1a-49a1-ae56-24714253bf91

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
import Theorems.hex_7a.hex_1e.Thm_Scott1980_Neighborhood_atomE_subset_master

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) : YseqE E split X Δ n ⊆ E.master :=
  Set.iUnion_subset fun δ' =>
    atomE_subset_master E split X Δ hΔ hEmne hsplit (extendTrue δ') (n + 1)
end Scott1980.Neighborhood
