-- Prove2me | solution 2 for Kissing4Box_root_xL_yR_zR_xR.group04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:29.777434+00:00
-- url     : https://prove2.me/submissions/f4e0745d-8a11-43d1-8d79-1d397d531d2f

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ((bisectPair rootGramDegree gram_root0s1s1 .y).2 = gram_root0s1s1s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1 .z).1 (bisectPair rootGramDegree gram_root0s1s1s1 .z).1 t_root0s1s1s1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root0s1s1s1 .z).2 = poly_root0s1s1s1s1) ∧
  ((bisectPair rootGramDegree gram_root0s1s1s1 .z).2 = gram_root0s1s1s1s1) := by
  first | rfl | decide
