-- Prove2me | solution 3 for ULHC.T.bwdT_time
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:55:33.00877+00:00
-- url     : https://prove2.me/submissions/401c272a-59a1-4f4a-ae21-710b58a75ce5

import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
import Definitions.hex_46.hex_af.Def_ULHC_CostTwoFactor
import Definitions.hex_17.hex_8a.Def_ULHC_Timed_TwoFactor
set_option autoImplicit true
open ULHC ULHC.T
open Finset TF
theorem solution (V : Finset Pt) (F : Finset Edge) (L : Finset Pt) (v : Pt) (e : Edge) :
    (bwdT V F L v e).time = 8 := by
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
  | (try unfold bwdT; try unfold time; first | rfl | ring | abel | norm_num | simp_all | grind)
