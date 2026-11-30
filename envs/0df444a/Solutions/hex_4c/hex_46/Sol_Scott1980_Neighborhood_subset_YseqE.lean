-- Prove2me | solution 1 for Scott1980.Neighborhood.subset_YseqE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:20:02.675045+00:00
-- url     : https://prove2.me/submissions/b0ae3d59-6a77-4c36-8537-379449850b40

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit
omit hΔ hEmne hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution {n : ℕ} (δ' : Fin n → Bool) :
    atomE E split X Δ (extendTrue δ') (n + 1) ⊆ YseqE E split X Δ n :=
  Set.subset_iUnion (fun δ' => atomE E split X Δ (extendTrue δ') (n + 1)) δ'
end Scott1980.Neighborhood
