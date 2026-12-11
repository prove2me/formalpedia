-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xL.group04_fact3
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:33:07.759003+00:00
-- url     : https://prove2.me/submissions/586c8b90-6455-44f6-94f0-bfe1903e6f2e

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s0 .x).2 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root1s1s1s1 .y).1 .x).2 t_root1s1s1s1s0s1 = true) := by
  decide +kernel

#print axioms solution
