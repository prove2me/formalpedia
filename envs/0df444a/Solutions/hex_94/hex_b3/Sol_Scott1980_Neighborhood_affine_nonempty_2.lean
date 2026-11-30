-- Prove2me | solution 2 for Scott1980.Neighborhood.affine_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:22.37841+00:00
-- url     : https://prove2.me/submissions/e401bd0c-0bf3-4948-99f8-6d5dedefb0de

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex
import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution {k ℓ : ℕ} (hℓ : ℓ < 2 ^ k) : (affine k ℓ).Nonempty :=
  ⟨ℓ, Nat.mod_eq_of_lt hℓ⟩
end Scott1980.Neighborhood
