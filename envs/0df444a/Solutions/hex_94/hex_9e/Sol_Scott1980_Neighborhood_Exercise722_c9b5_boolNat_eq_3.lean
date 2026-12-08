-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise722.c9b5_boolNat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:04.259315+00:00
-- url     : https://prove2.me/submissions/4a2c085f-56cd-45b6-952d-be39c18c6e2d

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_03.hex_fd.Def_Scott1980_Neighborhood_Exercise722Presentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open Set Domain.Recursive
set_option maxHeartbeats 5000000
theorem solution (b : Bool) : Domain.Recursive.c9b5_boolNat b = boolNat b := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Domain.Recursive.c9b5_boolNat; try unfold boolNat; first | rfl | ring | abel | norm_num | simp_all | grind)
