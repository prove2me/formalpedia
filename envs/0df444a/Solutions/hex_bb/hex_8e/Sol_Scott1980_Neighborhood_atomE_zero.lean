-- Prove2me | solution 1 for Scott1980.Neighborhood.atomE_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:12:59.74159+00:00
-- url     : https://prove2.me/submissions/f76a39e7-1b62-48cf-86eb-ef81ab7e383e

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
namespace Scott1980.Neighborhood
theorem _root_.solution (δ : ℕ → Bool) : atomE E split X Δ δ 0 = E.master := rfl
end Scott1980.Neighborhood
