-- Prove2me | solution 1 for Scott1980.Neighborhood.atomU_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:15:31.525824+00:00
-- url     : https://prove2.me/submissions/3e99b78b-3d0d-4106-8fd4-fa48683ec9e0

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
namespace Scott1980.Neighborhood
theorem _root_.solution (δ : ℕ → Bool) : atomU split X Δ δ 0 = U.master := rfl
end Scott1980.Neighborhood
