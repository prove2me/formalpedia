-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xL.group06_fact3
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:33:02.509413+00:00
-- url     : https://prove2.me/submissions/073bee5d-a83f-4583-aaca-79cf5e2d818d

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree poly_root1s1s1s1s1 .y).2 = poly_root1s1s1s1s1s1) := by
  decide +kernel

#print axioms solution
