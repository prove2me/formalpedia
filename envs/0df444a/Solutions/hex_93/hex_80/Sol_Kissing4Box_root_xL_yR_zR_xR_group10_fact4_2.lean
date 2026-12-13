-- Prove2me | solution 2 for Kissing4Box_root_xL_yR_zR_xR.group10_fact4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T12:05:18.583705+00:00
-- url     : https://prove2.me/submissions/1b28d438-6caa-41d0-ac41-653e2526014f

import Mathlib
import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore
theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1s0 .z).2 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1s1s0 .z).2 t_root0s1s1s1s1s0s1s1s1s1s1s1s0s1 = true) := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | simp
  | (dsimp only; first | rfl | decide | norm_num | simp)
  | omega
  | grind
  | aesop
