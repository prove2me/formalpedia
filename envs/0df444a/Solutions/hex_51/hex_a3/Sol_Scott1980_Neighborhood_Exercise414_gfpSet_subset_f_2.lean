-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise414.gfpSet_subset_f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:09:29.70151+00:00
-- url     : https://prove2.me/submissions/dc8dde37-0cbd-4026-910f-a8c3e3cb69ee

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Theorems.hex_21.hex_e1.Thm_Scott1980_Neighborhood_Exercise414_subset_gfpSet

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}
namespace Scott1980.Neighborhood.Exercise414
theorem _root_.solution (f : Set A → Set A) (hf : Monotone f) :
    gfpSet f ⊆ f (gfpSet f) := by
  rintro a ⟨x, hx, hax⟩
  exact hf (subset_gfpSet f hx) (hx hax)
end Scott1980.Neighborhood.Exercise414
