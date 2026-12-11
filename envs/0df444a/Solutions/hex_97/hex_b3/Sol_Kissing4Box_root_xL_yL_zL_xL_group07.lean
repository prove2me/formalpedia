-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xL.group07
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:25:42.778492+00:00
-- url     : https://prove2.me/submissions/819ed883-10ce-4ea7-980c-f68fdfda99df

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s1s1 .x).2 (bisectPair rootGramDegree gram_root1s1s1s1s1s1 .x).2 t_root1s1s1s1s1s1s1 = true) := by
  decide +kernel

#print axioms solution
