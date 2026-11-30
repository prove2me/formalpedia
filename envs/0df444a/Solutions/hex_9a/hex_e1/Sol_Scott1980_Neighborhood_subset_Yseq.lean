-- Prove2me | solution 1 for Scott1980.Neighborhood.subset_Yseq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:45.301013+00:00
-- url     : https://prove2.me/submissions/237d622a-98ee-4f47-9c9a-db700838cd9d

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit
omit hΔ hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution {n : ℕ} (δ' : Fin n → Bool) :
    atomU split X Δ (extendTrue δ') (n + 1) ⊆ Yseq split X Δ n :=
  Set.subset_iUnion (fun δ' => atomU split X Δ (extendTrue δ') (n + 1)) δ'
end Scott1980.Neighborhood
