-- Prove2me | solution 2 for ULHC.T.fnbrT_ret
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:15.133206+00:00
-- url     : https://prove2.me/submissions/2d04cb7c-7268-4bb6-8006-1d0fb91e7fc6

import Mathlib
import Definitions.hex_07.hex_99.Def_ULHC_Timed_TimeM
import Definitions.hex_1b.hex_8c.Def_ULHC_CostConn
import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
set_option autoImplicit true
open ULHC ULHC.T
open Finset
theorem solution (F : Finset Edge) (u : Pt) : (fnbrT F u).ret = fnbr F u := by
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
  | (try unfold fnbrT; try unfold ret; try unfold fnbr; first | rfl | ring | abel | norm_num | simp_all | grind)
