-- Prove2me | solution 2 for Kissing4Box_root_xL_yR_zR_xL.group01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:30.543121+00:00
-- url     : https://prove2.me/submissions/3022492e-6d40-40aa-92de-7329cea54543

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .y).1 = poly_root0) ∧
  ((bisectPair rootPolyDegree poly_root0 .z).1 = poly_root0s0) ∧
  ((bisectPair rootPolyDegree poly_root0s0 .y).1 = poly_root0s0s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0s0 .z).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).1 .z).1 .y).1 .z).1 t_root0s0s0s0 = true) := by
  first | rfl | decide
