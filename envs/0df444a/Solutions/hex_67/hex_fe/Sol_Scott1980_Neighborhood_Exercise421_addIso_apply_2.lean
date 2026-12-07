-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise421.addIso_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:14:02.737303+00:00
-- url     : https://prove2.me/submissions/c10f1a1c-6613-4454-9f3f-c5117ec24e0f

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
theorem solution (m n : ℕ) : (addIso m n : ℕ) = m + n := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
