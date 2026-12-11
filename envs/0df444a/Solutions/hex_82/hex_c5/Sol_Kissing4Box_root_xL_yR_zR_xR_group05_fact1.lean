-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xR.group05_fact1
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:33:13.769683+00:00
-- url     : https://prove2.me/submissions/b28a73c7-1d18-48ee-bb88-657875edb335

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree poly_root0s1s1s1s1 .x).1 = poly_root0s1s1s1s1s0) := by
  decide +kernel

#print axioms solution
