-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xL.group10
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:26:08.613468+00:00
-- url     : https://prove2.me/submissions/2b4458bf-d596-4779-96f2-367e35b1cf77

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem solution :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s1s1s1s1s1s1 .z).1 (bisectPair rootGramDegree gram_root1s1s1s1s1s1s1s1s1s1 .z).1 t_root1s1s1s1s1s1s1s1s1s1s0 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s1s1s1s1s1s1 .z).2 (bisectPair rootGramDegree gram_root1s1s1s1s1s1s1s1s1s1 .z).2 t_root1s1s1s1s1s1s1s1s1s1s1 = true) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

#print axioms solution
