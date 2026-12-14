-- Prove2me | solution 3 for NRR.SignedInterval.coord_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:46.262225+00:00
-- url     : https://prove2.me/submissions/169f9a2b-e4a1-4d78-bead-0e2c68c7e346

import Mathlib
import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval
theorem solution : coord left = -1 := by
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
  | (try unfold coord; try unfold left; first | rfl | ring | abel | norm_num | simp_all | grind)
