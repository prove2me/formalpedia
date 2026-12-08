-- Prove2me | solution 3 for Psi.cV_UDpair_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:43:49.003669+00:00
-- url     : https://prove2.me/submissions/d075f538-2245-4ed0-a8e6-129cc603ce2b

import Definitions.hex_3c.hex_6f.Def_RequestProject_Psi_Defs
import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
set_option autoImplicit true
open Psi
theorem solution : countValleys [true, false] true = 1 := by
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
  | (try unfold countValleys; try unfold true; try unfold false; first | rfl | ring | abel | norm_num | simp_all | grind)
