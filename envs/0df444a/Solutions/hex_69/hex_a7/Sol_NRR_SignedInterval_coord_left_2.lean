-- Prove2me | solution 2 for NRR.SignedInterval.coord_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:24.181544+00:00
-- url     : https://prove2.me/submissions/e2368781-6f3f-4ea0-91c7-818ad7ead117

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
