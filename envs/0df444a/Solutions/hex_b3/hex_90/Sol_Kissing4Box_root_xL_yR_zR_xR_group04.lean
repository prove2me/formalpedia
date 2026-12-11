-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xR.group04
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:26:40.19004+00:00
-- url     : https://prove2.me/submissions/a889dc7c-6318-47aa-857d-ab7344f267e4

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem solution :
  ((bisectPair rootGramDegree gram_root0s1s1 .y).2 = gram_root0s1s1s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1 .z).1 (bisectPair rootGramDegree gram_root0s1s1s1 .z).1 t_root0s1s1s1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root0s1s1s1 .z).2 = poly_root0s1s1s1s1) ∧
  ((bisectPair rootGramDegree gram_root0s1s1s1 .z).2 = gram_root0s1s1s1s1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
