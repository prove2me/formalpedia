-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xR.group05
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:40:26.771522+00:00
-- url     : https://prove2.me/submissions/e199636f-802a-4082-b7d5-0183ba79d474

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
import Theorems.hex_82.hex_c5.Thm_Kissing4Box_root_xL_yR_zR_xR_group05_fact1
import Theorems.hex_3f.hex_8c.Thm_Kissing4Box_root_xL_yR_zR_xR_group05_fact2
import Theorems.hex_7f.hex_8c.Thm_Kissing4Box_root_xL_yR_zR_xR_group05_fact3
import Theorems.hex_36.hex_8e.Thm_Kissing4Box_root_xL_yR_zR_xR_group05_fact4

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree poly_root0s1s1s1s1 .x).1 = poly_root0s1s1s1s1s0) ∧
  ((bisectPair rootGramDegree gram_root0s1s1s1s1 .x).1 = gram_root0s1s1s1s1s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0 .y).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0 .y).1 t_root0s1s1s1s1s0s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root0s1s1s1s1s0 .y).2 = poly_root0s1s1s1s1s0s1) := by
  exact ⟨Kissing4Box_root_xL_yR_zR_xR.group05_fact1, Kissing4Box_root_xL_yR_zR_xR.group05_fact2, Kissing4Box_root_xL_yR_zR_xR.group05_fact3, Kissing4Box_root_xL_yR_zR_xR.group05_fact4⟩

#print axioms solution
