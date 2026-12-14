-- Prove2me | solution 2 for AesGcmPlain.E192T3Seg.v_keep_pg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:20:23.79636+00:00
-- url     : https://prove2.me/submissions/402030db-a544-4fa2-a653-fe3026d1ef7e

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_16.hex_24.Def_PlnG000
open AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T
theorem solution (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iE192T3 s).vregs.regs r = s.vregs.regs r := by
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
  | (try unfold runI; try unfold iE192T3; try unfold vregs.regs; first | rfl | ring | abel | norm_num | simp_all | grind)
