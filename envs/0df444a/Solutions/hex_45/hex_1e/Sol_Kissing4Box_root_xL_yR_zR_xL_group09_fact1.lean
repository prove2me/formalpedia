-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xL.group09_fact1
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:32:59.947506+00:00
-- url     : https://prove2.me/submissions/b0f8ed32-eb09-4061-99b9-8259c1e16028

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem solution :
  ((bisectPair rootGramDegree gram_root1s1s1s1s1s1s1s1 .x).2 = gram_root1s1s1s1s1s1s1s1s1) := by
  decide +kernel

#print axioms solution
