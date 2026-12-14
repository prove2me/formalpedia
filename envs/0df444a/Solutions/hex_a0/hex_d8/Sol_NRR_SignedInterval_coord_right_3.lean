-- Prove2me | solution 3 for NRR.SignedInterval.coord_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:46.311946+00:00
-- url     : https://prove2.me/submissions/a8e5e322-2eb6-4ca1-850d-580d1235ba4f

import Mathlib
import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval
theorem solution : coord right = 1 := by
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
  | (try unfold coord; try unfold right; first | rfl | ring | abel | norm_num | simp_all | grind)
