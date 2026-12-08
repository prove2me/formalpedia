-- Prove2me | solution 3 for ULHC.T.isCellT_time
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:55:35.136624+00:00
-- url     : https://prove2.me/submissions/a3029f28-3dee-442f-b881-ab99f96644e9

import Definitions.hex_07.hex_99.Def_ULHC_Timed_TimeM
import Definitions.hex_1b.hex_8c.Def_ULHC_CostConn
import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
set_option autoImplicit true
open ULHC ULHC.T
open Finset
theorem solution (V : Finset Pt) (c : Pt) : (isCellT V c).time = 7 := by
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
  | (try unfold isCellT; try unfold time; first | rfl | ring | abel | norm_num | simp_all | grind)
