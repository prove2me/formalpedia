-- Prove2me | solution 1 for Scott1980.Neighborhood.sub_leastMap_rel_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:43.808507+00:00
-- url     : https://prove2.me/submissions/44a9379c-6a6d-452d-830a-08efdcc9aed9

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
import Definitions.hex_af.hex_2e.Def_Scott1980_Neighborhood_Theorem86c
import Theorems.hex_75.hex_30.Thm_Scott1980_Neighborhood_sub_rel_iff_exists_index
import Theorems.hex_2c.hex_20.Thm_Scott1980_Neighborhood_Xenum_codePair
import Theorems.hex_be.hex_68.Thm_Scott1980_Neighborhood_leastMap_Xenum_rel


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Sub8_6
variable {α : Type*} {E : NeighborhoodSystem α}
variable (P : ComputablePresentation E) (gN : ℕ → ℕ)
  (hgN : ∀ c, gN c = 1 ↔
    (stepFun (funListOf P P (decodeList c)) : Set (ApproximableMap E E)).Nonempty)
namespace Scott1980.Neighborhood
theorem _root_.solution (n a b : ℕ) :
    (sub (toApproxMap ((funSpace E E).principal (Xenum_mem P P gN hgN n)))).rel
        (P.X a) (P.X b) ↔
      ∃ y : ℕ, Xenum P P gN n ⊆ Xenum P P gN (codePair y y) ∧
        P.X a ⊆ P.X y ∧ P.X y ⊆ P.X b := by
  rw [sub_rel_iff_exists_index P]
  refine exists_congr (fun y => ?_)
  rw [leastMap_Xenum_rel P gN hgN n y y, Xenum_codePair P gN hgN y y]
end Scott1980.Neighborhood
