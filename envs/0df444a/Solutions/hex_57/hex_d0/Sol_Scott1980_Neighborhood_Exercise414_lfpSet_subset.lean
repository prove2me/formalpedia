-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise414.lfpSet_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:05:37.638568+00:00
-- url     : https://prove2.me/submissions/3c07a806-177e-45c2-b0a1-4542be239235

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}
namespace Scott1980.Neighborhood.Exercise414
theorem _root_.solution (f : Set A → Set A) {x : Set A} (hx : f x ⊆ x) : lfpSet f ⊆ x :=
  fun _ ha => ha x hx
end Scott1980.Neighborhood.Exercise414
