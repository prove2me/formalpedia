-- Prove2me | solution 2 for Kissing4Box_root_xL_yR_zR_xR.group08_fact2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:47.773927+00:00
-- url     : https://prove2.me/submissions/4a629cdb-fa66-4363-913c-198c3eb68ba8

import Mathlib
import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore
theorem solution :
  ((bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1 .z).2 = gram_root0s1s1s1s1s0s1s1s1s1) := by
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
  | (try unfold bisectPair; try unfold rootGramDegree; try unfold gram_root0s1s1s1s1s0s1s1s1; first | rfl | ring | abel | norm_num | simp_all | grind)
