-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xR.group07
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:41:09.255472+00:00
-- url     : https://prove2.me/submissions/4b1c9c74-0e05-4329-8fc1-c370bd3647b0

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
import Theorems.hex_8b.hex_84.Thm_Kissing4Box_root_xL_yR_zR_xR_group07_fact1
import Theorems.hex_68.hex_8f.Thm_Kissing4Box_root_xL_yR_zR_xR_group07_fact2
import Theorems.hex_09.hex_18.Thm_Kissing4Box_root_xL_yR_zR_xR_group07_fact3
import Theorems.hex_54.hex_04.Thm_Kissing4Box_root_xL_yR_zR_xR_group07_fact4

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1 .y).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1 .y).1 t_root0s1s1s1s1s0s1s1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1 .y).2 = poly_root0s1s1s1s1s0s1s1s1) ∧
  ((bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1 .y).2 = gram_root0s1s1s1s1s0s1s1s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1 .z).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1 .z).1 t_root0s1s1s1s1s0s1s1s1s0 = true) := by
  exact ⟨Kissing4Box_root_xL_yR_zR_xR.group07_fact1, Kissing4Box_root_xL_yR_zR_xR.group07_fact2, Kissing4Box_root_xL_yR_zR_xR.group07_fact3, Kissing4Box_root_xL_yR_zR_xR.group07_fact4⟩

#print axioms solution
