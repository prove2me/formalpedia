-- Prove2me | solution 2 for Kissing4Box_root_xL_yR_zR_xL.group09_fact1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:46.808688+00:00
-- url     : https://prove2.me/submissions/d78944da-9ab9-46e0-81d7-54791433e08d

import Mathlib
import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore
theorem solution :
  ((bisectPair rootGramDegree gram_root1s1s1s1s1s1s1s1 .x).2 = gram_root1s1s1s1s1s1s1s1s1) := by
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
  | (try unfold bisectPair; try unfold rootGramDegree; try unfold gram_root1s1s1s1s1s1s1s1; first | rfl | ring | abel | norm_num | simp_all | grind)
