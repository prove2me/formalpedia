-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise514.Fun_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:20.305846+00:00
-- url     : https://prove2.me/submissions/78146c0a-7d78-453b-b3a8-58be1de80ac1

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513
namespace Scott1980.Neighborhood.Exercise514
theorem _root_.solution {u u' x x' : Set ℕ} (hu : u ⊆ u') (hx : x ⊆ x') : Fun u x ⊆ Fun u' x' := by
  rintro m ⟨ns, hns, htag⟩
  exact ⟨ns, fun n hn => hx (hns n hn), hu htag⟩
end Scott1980.Neighborhood.Exercise514
