-- Prove2me | solution 2 for AesGcmPlain.D128T3Seg.v_keep_pd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:20:23.746108+00:00
-- url     : https://prove2.me/submissions/39445d49-11a9-4065-881f-af0893ddc6d3

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000
open AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T
theorem solution (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iD128T3 s).vregs.regs r = s.vregs.regs r := by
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
  | (try unfold runI; try unfold iD128T3; try unfold vregs.regs; first | rfl | ring | abel | norm_num | simp_all | grind)
