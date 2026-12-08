-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise421.addIso_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:29:12.641074+00:00
-- url     : https://prove2.me/submissions/ff14ee4d-3653-4a32-b819-8bc364df5a3f

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
theorem solution (m n : ℕ) : (addIso m n : ℕ) = m + n := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
