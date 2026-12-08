-- Prove2me | solution 3 for ULHC.T.latOKT_time
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:54:59.697236+00:00
-- url     : https://prove2.me/submissions/c2224b2a-c831-47a9-92f1-09a7fe694329

import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
import Definitions.hex_6c.hex_ce.Def_ULHC_CostStrips
import Definitions.hex_d8.hex_b3.Def_ULHC_Timed_Strips
set_option autoImplicit true
open ULHC ULHC.T
open Finset
theorem solution (F : Finset Edge) (c : Pt) (s : Side) (j : ℕ) : (latOKT F c s j).time = 5 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold latOKT; try unfold time; first | rfl | omega | ring | norm_num | simp_all | grind)
