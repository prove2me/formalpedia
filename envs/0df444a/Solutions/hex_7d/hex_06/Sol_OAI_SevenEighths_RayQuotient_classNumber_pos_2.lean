-- Prove2me | solution 2 for OAI.SevenEighths.RayQuotient.classNumber_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:47.74358+00:00
-- url     : https://prove2.me/submissions/d6001245-0d93-4869-ba64-cc86ab983cc8

import Definitions.hex_96.hex_eb.Def_OAI_NumberTheory_DirichletL_RayOrthogonality
import Definitions.hex_47.hex_85.Def_OAI_NumberTheory_DirichletL_RayQuotient
set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.RayQuotient
open SevenEighths.RayOrthogonality
open scoped Classical
noncomputable section
variable {A : Type*} [CommRing A] (M : Ideal A) [Finite (A ⧸ M)]
    (H : Subgroup (A ⧸ M)ˣ) (hH : globalUnits M ≤ H)
theorem solution : 0 < classNumber M H := by 
  first | positivity | simp
