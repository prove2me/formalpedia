-- Prove2me | solution 2 for ULHC.T.time_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:10.839486+00:00
-- url     : https://prove2.me/submissions/e26f84cf-4033-4a37-8394-28dc45be36f5

import Mathlib
import Definitions.hex_4d.hex_33.Def_ULHC_Algorithm
import Definitions.hex_07.hex_99.Def_ULHC_Timed_TimeM
set_option autoImplicit true
open ULHC ULHC.T
open Finset
variable {α β : Type}
theorem solution (a : α) : (pure a : TimeM α).time = 0 := by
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
  | (try unfold TimeM; try unfold time; first | rfl | ring | abel | norm_num | simp_all | grind)
