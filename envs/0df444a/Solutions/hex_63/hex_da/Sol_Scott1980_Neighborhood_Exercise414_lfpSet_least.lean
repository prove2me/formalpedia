-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise414.lfpSet_least
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:09:31.774974+00:00
-- url     : https://prove2.me/submissions/a9324904-3c9e-472b-9817-21f0b055bc72

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Theorems.hex_57.hex_d0.Thm_Scott1980_Neighborhood_Exercise414_lfpSet_subset

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}
namespace Scott1980.Neighborhood.Exercise414
theorem _root_.solution (f : Set A → Set A) {y : Set A} (hy : f y = y) :
    lfpSet f ⊆ y := lfpSet_subset f (le_of_eq hy)
end Scott1980.Neighborhood.Exercise414
